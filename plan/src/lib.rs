//! `plan!`: straight-line code with waits, compiled to a state machine whose state is data.
//!
//! ## What a user writes, and what the macro gives back
//!
//! A user writes a function whose body is ordinary Rust. Six macros may stand in that body:
//!
//! * `spawn!(Request(..))` starts a request and gives a `Handle`.
//! * `wait!(handle)` waits for that handle's answer.
//! * `ask!(Request(..))` starts a request and waits for its answer.
//! * `each!(xs, |x| Request(..))` starts one request per item of a collection.
//! * `first!(a, b)` gives the answer of whichever of two sides arrives first.
//! * `call!(other(..))` runs another plan.
//!
//! The macro gives back a module named after the plan. That module holds a `State` type, a
//! `start` function, and a `run` function. Each call to `run` carries the state to the next
//! wait, or to the plan's answer.
//!
//! The state is plain data. A user can print it, clone it, keep it and resume from it. No
//! field of it holds a closure, a borrow or a stack frame.
//!
//! Every value that lives across a wait is a plan local. A plan local is a `let` with a
//! written type, or a `let` that a wait initialises. The macro keeps each plan local in a
//! field of `State`. A name bound any other way does not survive a wait. Code that reads
//! such a name after a wait is a compile error, and the error names it.
//!
//! A plan takes type parameters, with bounds: `fn tries<R: Retry>(r: R) -> .. in Req, Got`.
//! Its state is then `State<R>`, and a call names the arguments: `call!(tries::<Hold>(..))`.
//! A plan takes types alone. A lifetime puts a borrow in the state, and the state is data.
//!
//! A plan holds no loops. A plan that repeats calls itself with `call!`, and a called plan's
//! state is boxed.
//!
//! ## Implementation: the transform
//!
//! The transform is core.async's `go`, narrowed. The macro rewrites one thing: the
//! control-flow spine that holds a suspension. The suspensions are `ask!`, `wait!`,
//! `first!`, `each!` and `call!`. The macro rewrites that spine into blocks, each of which
//! ends where the plan waits. It keeps every other expression as written, with `return` and
//! `spawn!` aside.
//!
//! A plan local is an `Option<T>` field of `State`. The macro moves it into a Rust local
//! when a block starts, and back into the field when the block hands over. It moves exactly
//! the locals that the next blocks read. Plainly, the macro copies nothing that no later
//! block reads. Algebraically, the analysis is liveness over the block graph. The state
//! machine is the plan term defunctionalised: the state is a pair of code and environment,
//! and one fixed `step` is `apply`. The proof is `code-simulates` and `code-runs`, in
//! `src/nonblocking/experimental/agda/Defun.agda` of the `machines` crate.
//!
//! ## Implementation: the two further copies of the body
//!
//! The macro emits the body a second time, unchanged, in a `__shadow` module. The compiler
//! type-checks that copy, and nothing runs it. So the compiler reports types, moves and
//! initialisation at the user's own code. The `Handle` of the checked copy is neither `Copy`
//! nor `Clone`. The move check on that copy is what says a handle is dead. `first!(a, b)`
//! consumes both of its sides, and `first!(&mut a, b)` keeps `a`.
//!
//! The macro emits the body a third time, as `direct`: the body as written, with each wait
//! blocking until its answer arrives. Plainly, `direct` is the answer the state machine
//! owes. Algebraically, `direct` is the term and the state machine is its compilation. On
//! one deterministic runner the two agree, on the answer and on every request the world
//! sees (`src/nonblocking/experimental/agda/Defun.agda`, `code-runs`).
//! `machines::nonblocking::experimental::direct` runs the term,
//! `machines::nonblocking::experimental::traced` runs the machine, and a test compares them
//! for each plan.
// A proc macro over syn's trees, read with std's iterators and kept in std's collections, as
// `machines-lint` is; its few loops are marked.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]

use proc_macro::TokenStream as TS;
use proc_macro2::{Delimiter, Group, Ident, Literal, Span, TokenStream, TokenTree};
use quote::{format_ident, quote, quote_spanned, ToTokens};
use std::collections::{BTreeMap, BTreeSet};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::visit_mut::VisitMut;
use syn::{parse_quote, Attribute, Block, Expr, Macro, Pat, Stmt, Token, Type, Visibility};

const SUSPEND: [&str; 4] = ["ask", "wait", "first", "call"];

// ═══════════════════════════════════════════════════════════════ input

struct PlanFn {
    attrs: Vec<Attribute>,
    vis: Visibility,
    name: Ident,
    /// Type parameters and their bounds: `fn tries<R: Retry>(..) -> .. in Req, Got where ..`.
    generics: syn::Generics,
    params: Vec<(Ident, Type)>,
    out: Type,
    req: Type,
    got: Type,
    body: Block,
}
struct Plans(Vec<PlanFn>);
impl Parse for Plans {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut plans = Vec::new();
        // allow(loop): parse plans until the input is empty.
        while !input.is_empty() {
            let attrs = input.call(Attribute::parse_outer)?;
            let vis: Visibility = input.parse()?;
            input.parse::<Token![fn]>()?;
            let name: Ident = input.parse()?;
            let mut generics: syn::Generics = input.parse()?;
            let content;
            syn::parenthesized!(content in input);
            let params = Punctuated::<syn::PatType, Token![,]>::parse_terminated(&content)?
                .into_iter()
                .map(|p| match *p.pat {
                    Pat::Ident(i) if i.by_ref.is_none() && i.subpat.is_none() => {
                        Ok((i.ident, *p.ty))
                    }
                    other => Err(syn::Error::new(
                        other.span(),
                        "a plan's parameters are plain names",
                    )),
                })
                .collect::<syn::Result<_>>()?;
            input.parse::<Token![->]>()?;
            let out: Type = input.parse()?;
            input.parse::<Token![in]>()?;
            let req: Type = input.parse()?;
            input.parse::<Token![,]>()?;
            let got: Type = input.parse()?;
            generics.where_clause = input.parse()?;
            if let Some(p) = generics
                .params
                .iter()
                .find(|p| !matches!(p, syn::GenericParam::Type(_)))
            {
                return Err(syn::Error::new(
                    p.span(),
                    "a plan's generic parameters are types: its state is data, with no borrows",
                ));
            }
            let body: Block = input.parse()?;
            plans.push(PlanFn {
                attrs,
                vis,
                name,
                generics,
                params,
                out,
                req,
                got,
                body,
            });
        }
        Ok(Plans(plans))
    }
}

#[proc_macro]
pub fn plan(input: TS) -> TS {
    let Plans(plans) = syn::parse_macro_input!(input as Plans);
    plans.iter().map(generate).collect::<TokenStream>().into()
}

// ═══════════════════════════════════════════════════════════════ a called plan

/// `call!(m::<A, B>(..))`: the plan's module `m`, and its type arguments, if any.
#[derive(Clone)]
struct Callee {
    module: syn::Path,
    args: Option<TokenStream>,
}
impl Callee {
    fn of(path: &syn::Path) -> Self {
        let mut module = path.clone();
        let args = module.segments.last_mut().and_then(|last| {
            match std::mem::replace(&mut last.arguments, syn::PathArguments::None) {
                syn::PathArguments::AngleBracketed(a) => {
                    let a = a.args;
                    Some(quote!(#a))
                }
                _ => None,
            }
        });
        Callee { module, args }
    }
    /// `m::State<A, B>`
    fn state(&self) -> TokenStream {
        let m = &self.module;
        match &self.args {
            Some(a) => quote!(#m::State<#a>),
            None => quote!(#m::State),
        }
    }
    /// `m::f::<A, B>`
    fn func(&self, f: &str) -> TokenStream {
        let (m, f) = (&self.module, format_ident!("{}", f));
        match &self.args {
            Some(a) => quote!(#m::#f::<#a>),
            None => quote!(#m::#f),
        }
    }
    /// What `<m::State<..> as Plan>` says.
    fn says(&self, item: &str) -> TokenStream {
        let (s, i) = (self.state(), format_ident!("{}", item));
        quote!(<#s as ::machines::nonblocking::experimental::Plan>::#i)
    }
    /// `m::<A>`, as a person writes it.
    fn shown(&self) -> String {
        let tight = |t: &dyn ToTokens| {
            let s = t.to_token_stream().to_string();
            [
                (" ::", "::"),
                (":: ", "::"),
                (" <", "<"),
                ("< ", "<"),
                (" >", ">"),
                (" ,", ","),
            ]
            .iter()
            .fold(s, |s, (a, b)| s.replace(a, b))
        };
        match &self.args {
            Some(a) => format!("{}::<{}>", tight(&self.module), tight(a)),
            None => tight(&self.module),
        }
    }
    fn same_plan(&self, other: &Callee) -> bool {
        self.module == other.module
            && self.args.as_ref().map(ToString::to_string)
                == other.args.as_ref().map(ToString::to_string)
    }
}

// ═══════════════════════════════════════════════════════════════ finding suspensions

fn mac_name(m: &Macro) -> Option<String> {
    m.path.get_ident().map(Ident::to_string)
}
fn is_suspension(m: &Macro) -> bool {
    mac_name(m).is_some_and(|n| SUSPEND.contains(&n.as_str()))
}
/// `e` is itself a suspension (perhaps in parentheses).
fn suspension_of(e: &Expr) -> Option<&Macro> {
    match e {
        Expr::Macro(m) if is_suspension(&m.mac) => Some(&m.mac),
        Expr::Paren(p) => suspension_of(&p.expr),
        Expr::Group(g) => suspension_of(&g.expr),
        _ => None,
    }
}
/// A suspension somewhere in `e`, outside closures, async blocks and items: the spine.
#[derive(Default)]
struct Finder(bool);
impl<'a> Visit<'a> for Finder {
    fn visit_macro(&mut self, m: &'a Macro) {
        self.0 |= is_suspension(m);
    }
    fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
    fn visit_expr_async(&mut self, _: &'a syn::ExprAsync) {}
    fn visit_item(&mut self, _: &'a syn::Item) {}
}
fn splits(e: &Expr) -> bool {
    let mut f = Finder::default();
    f.visit_expr(e);
    f.0
}
fn pat_names(p: &Pat) -> Vec<String> {
    #[derive(Default)]
    struct Names(Vec<String>);
    impl<'a> Visit<'a> for Names {
        fn visit_pat_ident(&mut self, i: &'a syn::PatIdent) {
            self.0.push(i.ident.to_string());
            syn::visit::visit_pat_ident(self, i);
        }
    }
    let mut n = Names::default();
    n.visit_pat(p);
    n.0
}

// ═══════════════════════════════════════════════════════════════ the lowering

#[derive(Clone)]
struct Local {
    field: String,
    ty: TokenStream,
}
/// What is in scope at the block the macro emits.
#[derive(Clone)]
struct Env {
    block: usize,
    /// The plan locals that are set when this block starts.
    init: BTreeMap<String, Local>,
    /// Plan locals declared in this block, so far.
    here: BTreeMap<String, Local>,
    /// Names bound in this block that do not survive a wait.
    transient: BTreeSet<String>,
    /// Names bound before a wait, still in scope, that do not survive it.
    lost: BTreeSet<String>,
}
impl Env {
    fn local(&self, name: &str) -> Option<&Local> {
        self.here.get(name).or_else(|| self.init.get(name))
    }
}
/// Where a value goes when an expression is done.
#[derive(Clone)]
enum Cont {
    /// It is the plan's answer.
    Return,
    /// It is dropped, and the plan goes on at block `.0`.
    Goto(usize),
    /// It is stored in a plan local, and the plan goes on at block `to`.
    Store { field: String, to: usize },
}
#[derive(Default)]
struct Blk {
    init: BTreeSet<String>,
    guard: TokenStream,
    code: TokenStream,
    mentions: BTreeSet<String>,
    succ: Vec<usize>,
    /// For a block that waits: what it waits for, in the user's words.
    label: String,
    /// For a block that waits on a called plan: the field holding it.
    sub: Option<String>,
    returns: bool,
}
struct GotoRec {
    from: usize,
    to: usize,
    here: Vec<String>,
    store: Option<String>,
}
struct Lw<'a> {
    pf: &'a PlanFn,
    blocks: Vec<Blk>,
    fields: Vec<(String, TokenStream)>,
    user: BTreeMap<String, String>,
    gotos: Vec<GotoRec>,
    subs: Vec<Callee>,
    races: bool,
    errors: Vec<syn::Error>,
    n: usize,
    /// The name that the wait the macro now lowers binds.
    hint: Option<String>,
    /// What each generated handle stands for.
    desc: BTreeMap<String, String>,
}

type Rest<'b> = Box<dyn FnOnce(&mut Lw, TokenStream, TokenStream, &mut Env) -> TokenStream + 'b>;

impl<'a> Lw<'a> {
    fn err(&mut self, span: Span, msg: impl std::fmt::Display) {
        self.errors.push(syn::Error::new(span, msg));
    }
    fn fresh(&mut self, base: &str) -> String {
        self.n += 1;
        if self.fields.iter().any(|(f, _)| f == base) || base.starts_with("__") {
            format!("{base}__{}", self.n)
        } else {
            base.to_string()
        }
    }
    fn temp(&mut self, base: &str, ty: TokenStream) -> Ident {
        let f = self.fresh(base);
        let f = if f == base {
            format!("{base}__{}", self.n)
        } else {
            f
        };
        self.fields.push((f.clone(), ty));
        format_ident!("{}", f)
    }
    /// A plan local, declared in the current block.
    fn declare(&mut self, env: &mut Env, name: &Ident, ty: TokenStream) {
        let n = name.to_string();
        if env.local(&n).is_some() {
            self.err(
                name.span(),
                format!(
                    "`{n}` shadows a plan local of the same name; plan locals are not shadowed"
                ),
            );
        }
        let field = self.fresh(&n);
        self.fields.push((field.clone(), ty.clone()));
        self.user.insert(field.clone(), n.clone());
        env.transient.remove(&n);
        env.here.insert(n, Local { field, ty });
    }
    fn new_block(&mut self, env: &Env) -> (usize, Env) {
        let id = self.blocks.len();
        let mut init = env.init.clone();
        init.extend(env.here.clone());
        self.blocks.push(Blk {
            init: init.values().map(|l| l.field.clone()).collect(),
            ..Blk::default()
        });
        let mut lost = env.lost.clone();
        lost.extend(env.transient.iter().cloned());
        (
            id,
            Env {
                block: id,
                init,
                here: BTreeMap::new(),
                transient: BTreeSet::new(),
                lost,
            },
        )
    }
    fn goto(&mut self, env: &Env, to: usize, store: Option<String>) -> TokenStream {
        let id = self.gotos.len();
        self.gotos.push(GotoRec {
            from: env.block,
            to,
            here: env.here.values().map(|l| l.field.clone()).collect(),
            store,
        });
        self.blocks[env.block].succ.push(to);
        let lit = Literal::usize_unsuffixed(id);
        quote!(__plan_goto!(#lit))
    }
    fn apply(&mut self, cont: &Cont, v: Option<TokenStream>, env: &Env) -> TokenStream {
        let v = v.unwrap_or_else(|| quote!(()));
        match cont {
            Cont::Return => {
                self.blocks[env.block].returns = true;
                quote!({ let __v = #v; __st.__at = u32::MAX; return ::core::option::Option::Some(__v); })
            }
            Cont::Goto(k) => {
                let g = self.goto(env, *k, None);
                quote!({ let _ = #v; #g })
            }
            Cont::Store { field, to } => {
                let g = self.goto(env, *to, Some(field.clone()));
                quote!({ let __v = #v; #g })
            }
        }
    }

    // ── raw code: kept as written, with `return` and `spawn!` rewritten, and scanned ──

    fn raw<T: ToTokens + Clone>(
        &mut self,
        node: &T,
        env: &Env,
        visit: impl FnOnce(&mut Raw, &mut T),
    ) -> TokenStream {
        let mut node = node.clone();
        let mut r = Raw::default();
        visit(&mut r, &mut node);
        self.errors.append(&mut r.errors);
        if r.returns {
            self.blocks[env.block].returns = true;
        }
        let bound: BTreeSet<&String> = r.binds.iter().map(|(n, _)| n).collect();
        // allow(loop): each name the raw code binds, checked against the plan locals.
        for (name, span) in &r.binds {
            if env.local(name).is_some() {
                self.err(*span, format!("`{name}` shadows a plan local of the same name; plan locals are not shadowed"));
            }
        }
        // allow(loop): each name the raw code mentions, sorted into kept, lost, or plain.
        for (name, span) in &r.mentions {
            if let Some(l) = env.init.get(name) {
                self.blocks[env.block].mentions.insert(l.field.clone());
            } else if env.lost.contains(name)
                && !env.here.contains_key(name)
                && !bound.contains(name)
            {
                self.err(
                    *span,
                    format!(
                        "`{name}` does not live across a wait: it was bound before one, without a type. \
                         Keep it with a typed `let {name}: T = ...;`"
                    ),
                );
            }
        }
        node.into_token_stream()
    }
    fn raw_expr(&mut self, e: &Expr, env: &Env) -> TokenStream {
        self.raw(e, env, |r, e| r.visit_expr_mut(e))
    }
    fn raw_stmt(&mut self, s: &Stmt, env: &Env) -> TokenStream {
        self.raw(s, env, |r, s| r.visit_stmt_mut(s))
    }
    fn raw_pat(&mut self, p: &Pat, env: &Env) -> TokenStream {
        self.raw(p, env, |r, p| r.visit_pat_mut(p))
    }

    // ── a wait: the current block ends; the rest is a new block ──

    fn suspend(&mut self, m: &Macro, env: &mut Env, rest: Rest<'_>) -> TokenStream {
        let got = &self.pf.got;
        let name = mac_name(m).unwrap_or_default();
        let span = m.span();
        let none = quote!(::core::option::Option::None);
        let some = quote!(::core::option::Option::Some);
        let req = &self.pf.req;
        let mut keep: Vec<String> = Vec::new();
        let mut label: String;
        let mut sub = None;
        let (pre, guard, val, vty) = match name.as_str() {
            "ask" => {
                let Ok(arg) = m.parse_body::<Expr>() else {
                    self.err(span, "ask!(Request(..)): one request");
                    return TokenStream::new();
                };
                let rty = match &arg {
                    Expr::Call(c) => match &*c.func {
                        Expr::Path(p) => Some(p.path.to_token_stream()),
                        _ => None,
                    },
                    Expr::Struct(s) => Some(s.path.to_token_stream()),
                    Expr::Path(p) => Some(p.path.to_token_stream()),
                    _ => None,
                };
                let Some(rty) = rty else {
                    self.err(
                        arg.span(),
                        "ask!(Request(..)) names its request's type; otherwise `let h: Handle<R> = spawn!(..);` then `wait!(h)`",
                    );
                    return TokenStream::new();
                };
                let arg = self.raw_expr(&arg, env);
                label = format!("ask!({rty})");
                let w = self.temp("__w", quote!(::machines::nonblocking::experimental::Slot));
                (
                    quote!(__st.#w = #some(__cx.spawn(#arg).slot());),
                    quote!(if !__cx.filed(__st.#w.unwrap()) { return #none; }),
                    quote!(__cx.take::<#rty>(__st.#w.take().unwrap())),
                    quote!(<#rty as ::machines::nonblocking::experimental::Asked<#got>>::Answer),
                )
            }
            "wait" => {
                let arg = m.parse_body::<Expr>().ok();
                let local = arg.as_ref().and_then(|a| match a {
                    Expr::Path(p) => p.path.get_ident().and_then(|i| {
                        env.local(&i.to_string())
                            .cloned()
                            .map(|l| (i.to_string(), l))
                    }),
                    _ => None,
                });
                let (Some(arg), Some((hname, local))) = (arg, local) else {
                    self.err(span, "wait!(h): `h` is a plan local holding a handle, `let h: Handle<R> = spawn!(..);`");
                    return TokenStream::new();
                };
                let h = self.raw_expr(&arg, env);
                let th = local.ty;
                let f = format_ident!("{}", local.field);
                let w =
                    quote!(<#th as ::machines::nonblocking::experimental::Waitable<#req, #got>>);
                keep.push(local.field.clone());
                label = self
                    .desc
                    .get(&hname)
                    .cloned()
                    .unwrap_or_else(|| format!("wait!({hname})"));
                (
                    quote!(),
                    quote!(if !#w::ready(__st.#f.as_mut().unwrap(), __cx) { return #none; }),
                    quote!(#w::take(#h, __cx)),
                    quote!(#w::Out),
                )
            }
            "first" => {
                // A side is a plan local by value (consumed: what loses is let go) or
                // `&mut local` (kept, to race again).
                let args = m
                    .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
                    .ok();
                let side = |a: &Expr| -> Option<(Expr, bool)> {
                    match a {
                        Expr::Reference(r) if r.mutability.is_some() => {
                            Some(((*r.expr).clone(), true))
                        }
                        Expr::Path(_) => Some((a.clone(), false)),
                        _ => None,
                    }
                };
                let locals: Option<Vec<(Expr, String, Local, bool)>> =
                    args.filter(|a| a.len() == 2).and_then(|args| {
                        args.iter()
                            .map(|a| {
                                let (e, kept) = side(a)?;
                                let Expr::Path(p) = &e else { return None };
                                let i = p.path.get_ident()?;
                                env.local(&i.to_string())
                                    .cloned()
                                    .map(|l| (e.clone(), i.to_string(), l, kept))
                            })
                            .collect()
                    });
                let Some(locals) = locals else {
                    self.err(
                        span,
                        "first!(a, b): two plan locals, each a handle or a `Vec` of handles; \
                         `&mut a` keeps a side to race again, `a` lets its losers go",
                    );
                    return TokenStream::new();
                };
                self.races = true;
                let (ea, eb) = (
                    self.raw_expr(&locals[0].0, env),
                    self.raw_expr(&locals[1].0, env),
                );
                let (ta, tb) = (&locals[0].2.ty, &locals[1].2.ty);
                let (fa, fb) = (
                    format_ident!("{}", locals[0].2.field),
                    format_ident!("{}", locals[1].2.field),
                );
                let ra =
                    quote!(<#ta as ::machines::nonblocking::experimental::Racer<#req, #got>>);
                let rb =
                    quote!(<#tb as ::machines::nonblocking::experimental::Racer<#req, #got>>);
                let let_go_a = (!locals[0].3).then(|| quote!(#ra::forsake(#ea, __cx);));
                let let_go_b = (!locals[1].3).then(|| quote!(#rb::forsake(#eb, __cx);));
                keep.extend([locals[0].2.field.clone(), locals[1].2.field.clone()]);
                let shown = |l: &(Expr, String, Local, bool)| {
                    if l.3 {
                        format!("&mut {}", l.1)
                    } else {
                        l.1.clone()
                    }
                };
                label = format!("first!({}, {})", shown(&locals[0]), shown(&locals[1]));
                (
                    quote!(),
                    quote!(let __won: ::machines::nonblocking::experimental::Slot = {
                        let mut __s = ::std::vec::Vec::new();
                        #ra::slots(__st.#fa.as_ref().unwrap(), &mut __s);
                        #rb::slots(__st.#fb.as_ref().unwrap(), &mut __s);
                        match __cx.first_of(&__s) {
                            #some(s) => s,
                            #none => return #none,
                        }
                    };),
                    quote!({
                        let mut __sa = ::std::vec::Vec::new();
                        #ra::slots(&#ea, &mut __sa);
                        let __w = if __sa.contains(&__won) {
                            ::machines::nonblocking::experimental::Either::Left(#ra::win(&mut #ea, __won, __cx))
                        } else {
                            ::machines::nonblocking::experimental::Either::Right(#rb::win(&mut #eb, __won, __cx))
                        };
                        #let_go_a
                        #let_go_b
                        __w
                    }),
                    quote!(::machines::nonblocking::experimental::Either<#ra::Won, #rb::Won>),
                )
            }
            "call" => {
                let call = m.parse_body::<Expr>().ok().and_then(|e| match e {
                    Expr::Call(c) => match *c.func {
                        Expr::Path(p) => Some((p.path, c.args)),
                        _ => None,
                    },
                    _ => None,
                });
                let Some((path, args)) = call else {
                    self.err(span, "call!(other_plan(args..))");
                    return TokenStream::new();
                };
                let args: Vec<_> = args.iter().map(|a| self.raw_expr(a, env)).collect();
                let callee = Callee::of(&path);
                let is_self = callee.module.is_ident(&self.pf.name);
                if !is_self && !self.subs.iter().any(|s| s.same_plan(&callee)) {
                    self.subs.push(callee.clone());
                }
                let (state, start, out) =
                    (callee.state(), callee.func("start"), callee.says("Out"));
                let c = self.temp("__c", quote!(::std::boxed::Box<#state>));
                label = format!("call!({})", callee.shown());
                sub = Some(c.to_string());
                (
                    quote!(__st.#c = #some(::std::boxed::Box::new(#start(#(#args),*)));),
                    quote!(
                        let __done: #out = match ::machines::nonblocking::experimental::Plan::run(&mut **__st.#c.as_mut().unwrap(), __cx) {
                            #some(v) => v,
                            #none => return #none,
                        };
                        __st.#c = #none;
                    ),
                    quote!(__done),
                    out.clone(),
                )
            }
            _ => unreachable!(),
        };
        let val = respan(val, span);
        if let Some(name) = self.hint.take() {
            label = format!("{name} = {label}");
        }
        let (r, mut env_r) = self.new_block(env);
        self.blocks[r].guard = guard;
        self.blocks[r].label = format!("{label}, line {}", span.unwrap().line());
        self.blocks[r].sub = sub;
        self.blocks[r].mentions.extend(keep);
        let g = self.goto(env, r, None);
        let code = rest(self, val, vty, &mut env_r);
        self.blocks[r].code = code;
        quote_spanned!(span=> #pre #g)
    }

    // ── statements ──

    fn stmts(&mut self, stmts: &[Stmt], cont: &Cont, env: &mut Env) -> TokenStream {
        let mut out = TokenStream::new();
        // allow(loop): the statements of a block, lowered in order, each knowing the rest.
        for (i, s) in stmts.iter().enumerate() {
            let rest = &stmts[i + 1..];
            let owned;
            let s = match s {
                Stmt::Macro(sm) => {
                    owned = Stmt::Expr(
                        Expr::Macro(syn::ExprMacro {
                            attrs: sm.attrs.clone(),
                            mac: sm.mac.clone(),
                        }),
                        sm.semi_token,
                    );
                    &owned
                }
                s => s,
            };
            match s {
                Stmt::Expr(e, None) if rest.is_empty() => {
                    if splits(e) {
                        out.extend(self.expr(e, cont, env));
                    } else {
                        let v = self.raw_expr(e, env);
                        out.extend(self.apply(cont, Some(v), env));
                    }
                    return out;
                }
                Stmt::Local(l) => {
                    let init = l.init.as_ref();
                    let (pat, ty) = match &l.pat {
                        Pat::Type(pt) => (&*pt.pat, Some(&*pt.ty)),
                        p => (p, None),
                    };
                    let ident = match pat {
                        Pat::Ident(i) if i.by_ref.is_none() && i.subpat.is_none() => {
                            Some(i.ident.clone())
                        }
                        _ => None,
                    };
                    let Some(init) = init.filter(|i| splits(&i.expr)) else {
                        // Not a wait: kept as written. A typed name is a plan local.
                        if let (Some(id), Some(ty), Some(init)) = (&ident, ty, init) {
                            if init.diverge.is_some() {
                                self.err(l.span(), "`let .. else` is not a plan local; drop the type to keep it plain");
                            }
                            let v = self.raw_expr(&init.expr, env);
                            let ty = ty.to_token_stream();
                            self.declare(env, id, ty.clone());
                            out.extend(quote!(let mut #id: #ty = #v;));
                        } else {
                            out.extend(self.raw_stmt(s, env));
                            env.transient.extend(pat_names(pat));
                        }
                        continue;
                    };
                    if init.diverge.is_some() {
                        self.err(
                            l.span(),
                            "`let .. else` with a wait: match on the wait instead",
                        );
                    }
                    if let Some(m) = suspension_of(&init.expr) {
                        let (pat, ty, ident) = (pat.clone(), ty.cloned(), ident.clone());
                        let (rest, cont) = (rest.to_vec(), cont.clone());
                        self.hint = ident.as_ref().map(Ident::to_string);
                        let code = self.suspend(
                            m,
                            env,
                            Box::new(move |this, v, vty, env_r| {
                                let mut c = match &ident {
                                    Some(id) => {
                                        let ty = ty.map_or(vty, |t| t.to_token_stream());
                                        this.declare(env_r, id, ty.clone());
                                        quote!(let mut #id: #ty = #v;)
                                    }
                                    None => {
                                        let p = this.raw_pat(&pat, env_r);
                                        env_r.transient.extend(pat_names(&pat));
                                        match ty {
                                            Some(t) => quote!(let #p: #t = #v;),
                                            None => quote!(let #p = #v;),
                                        }
                                    }
                                };
                                c.extend(this.stmts(&rest, &cont, env_r));
                                c
                            }),
                        );
                        out.extend(code);
                        return out;
                    }
                    let (Some(id), Some(ty)) = (ident, ty) else {
                        self.err(
                            l.span(),
                            "a `let` whose value comes through a wait needs a name and a written type: `let x: T = ...`",
                        );
                        return out;
                    };
                    let n = id.to_string();
                    if env.local(&n).is_some() {
                        self.err(id.span(), format!("`{n}` shadows a plan local of the same name; plan locals are not shadowed"));
                    }
                    let field = self.fresh(&n);
                    let ty = ty.to_token_stream();
                    self.fields.push((field.clone(), ty.clone()));
                    self.user.insert(field.clone(), n.clone());
                    let (k, mut env_k) = self.new_block(env);
                    env_k.init.insert(
                        n,
                        Local {
                            field: field.clone(),
                            ty,
                        },
                    );
                    self.blocks[k].init.insert(field.clone());
                    self.hint = self.user.get(&field).cloned();
                    let code = self.expr(&init.expr, &Cont::Store { field, to: k }, env);
                    let code_k = self.stmts(rest, cont, &mut env_k);
                    self.blocks[k].code = code_k;
                    out.extend(code);
                    return out;
                }
                Stmt::Expr(e, _) => {
                    if !splits(e) {
                        out.extend(self.raw_stmt(s, env));
                        continue;
                    }
                    if let Some(m) = suspension_of(e) {
                        let (rest, cont) = (rest.to_vec(), cont.clone());
                        out.extend(self.suspend(
                            m,
                            env,
                            Box::new(move |this, v, _, env_r| {
                                let mut c = quote!(let _ = #v;);
                                c.extend(this.stmts(&rest, &cont, env_r));
                                c
                            }),
                        ));
                        return out;
                    }
                    if let Some((lhs, op, m)) = assign_of(e) {
                        let (lhs, op, rest, cont) = (lhs.clone(), op, rest.to_vec(), cont.clone());
                        out.extend(self.suspend(
                            m,
                            env,
                            Box::new(move |this, v, _, env_r| {
                                let l = this.raw_expr(&lhs, env_r);
                                let mut c = quote!(#l #op #v;);
                                c.extend(this.stmts(&rest, &cont, env_r));
                                c
                            }),
                        ));
                        return out;
                    }
                    if matches!(e, Expr::Return(_)) {
                        out.extend(self.expr(e, cont, env));
                        return out;
                    }
                    let (k, mut env_k) = self.new_block(env);
                    let code = self.expr(e, &Cont::Goto(k), env);
                    let code_k = self.stmts(rest, cont, &mut env_k);
                    self.blocks[k].code = code_k;
                    out.extend(code);
                    return out;
                }
                Stmt::Item(_) => out.extend(s.to_token_stream()),
                Stmt::Macro(_) => unreachable!(),
            }
        }
        out.extend(self.apply(cont, None, env));
        out
    }

    // ── expressions that contain a wait ──

    fn expr(&mut self, e: &Expr, cont: &Cont, env: &mut Env) -> TokenStream {
        if let Some(m) = suspension_of(e) {
            let cont = cont.clone();
            return self.suspend(
                m,
                env,
                Box::new(move |this, v, _, env_r| this.apply(&cont, Some(v), env_r)),
            );
        }
        match e {
            Expr::Paren(p) => self.expr(&p.expr, cont, env),
            Expr::Group(g) => self.expr(&g.expr, cont, env),
            Expr::Block(b) if b.label.is_none() => {
                let mut inner = env.clone();
                let c = self.stmts(&b.block.stmts, cont, &mut inner);
                quote!({ #c })
            }
            Expr::If(i) => {
                if splits(&i.cond) {
                    self.err(
                        i.cond.span(),
                        "a wait in a condition: `let c = ask!(..);` first, then `if c`",
                    );
                    return TokenStream::new();
                }
                let cond = self.raw_expr(&i.cond, env);
                let mut env_then = env.clone();
                if let Expr::Let(l) = &*i.cond {
                    env_then.transient.extend(pat_names(&l.pat));
                }
                let then = self.branch(&i.then_branch, cont, &mut env_then);
                let els = match &i.else_branch {
                    Some((_, e)) if splits(e) => {
                        let mut env_else = env.clone();
                        self.expr(e, cont, &mut env_else)
                    }
                    Some((_, e)) => {
                        let v = self.raw_expr(e, env);
                        self.apply(cont, Some(v), env)
                    }
                    None => self.apply(cont, None, env),
                };
                quote!(if #cond { #then } else { #els })
            }
            Expr::Match(m) => {
                if let Some(s) = suspension_of(&m.expr) {
                    let (arms, cont) = (m.arms.clone(), cont.clone());
                    return self.suspend(
                        s,
                        env,
                        Box::new(move |this, v, _, env_r| this.arms(v, &arms, &cont, env_r)),
                    );
                }
                if splits(&m.expr) {
                    self.err(
                        m.expr.span(),
                        "a wait inside a scrutinee: `match ask!(..)` or `let v = ask!(..);` first",
                    );
                    return TokenStream::new();
                }
                let s = self.raw_expr(&m.expr, env);
                self.arms(s, &m.arms, cont, env)
            }
            Expr::Return(r) => match &r.expr {
                None => self.apply(&Cont::Return, None, env),
                Some(x) if splits(x) => self.expr(x, &Cont::Return, env),
                Some(x) => {
                    let v = self.raw_expr(x, env);
                    self.apply(&Cont::Return, Some(v), env)
                }
            },
            e if assign_of(e).is_some() => {
                let (lhs, op, m) = assign_of(e).unwrap();
                let (lhs, cont) = (lhs.clone(), cont.clone());
                self.suspend(
                    m,
                    env,
                    Box::new(move |this, v, _, env_r| {
                        let l = this.raw_expr(&lhs, env_r);
                        let after = this.apply(&cont, None, env_r);
                        quote!(#l #op #v; #after)
                    }),
                )
            }
            Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) => {
                self.err(e.span(), "a plan has no loops with waits in them: repeat by calling a plan, `call!(again(..))`");
                TokenStream::new()
            }
            e => {
                self.err(
                    e.span(),
                    "a wait here cannot be split out of the expression around it: bind it first, `let v = ask!(..);`",
                );
                TokenStream::new()
            }
        }
    }
    fn branch(&mut self, b: &Block, cont: &Cont, env: &mut Env) -> TokenStream {
        let as_expr = Expr::Block(syn::ExprBlock {
            attrs: vec![],
            label: None,
            block: b.clone(),
        });
        if splits(&as_expr) {
            let c = self.stmts(&b.stmts, cont, env);
            quote!({ #c })
        } else {
            let v = self.raw_expr(&as_expr, env);
            self.apply(cont, Some(v), env)
        }
    }
    fn arms(
        &mut self,
        scrutinee: TokenStream,
        arms: &[syn::Arm],
        cont: &Cont,
        env: &mut Env,
    ) -> TokenStream {
        let arms: Vec<_> = arms
            .iter()
            .map(|a| {
                let mut env_a = env.clone();
                let pat = self.raw_pat(&a.pat, &env_a);
                env_a.transient.extend(pat_names(&a.pat));
                let guard = a.guard.as_ref().map(|(_, g)| {
                    if splits(g) {
                        self.err(g.span(), "a wait in a match guard");
                    }
                    let g = self.raw_expr(g, &env_a);
                    quote!(if #g)
                });
                let body = if splits(&a.body) {
                    self.expr(&a.body, cont, &mut env_a)
                } else {
                    let v = self.raw_expr(&a.body, &env_a);
                    self.apply(cont, Some(v), &env_a)
                };
                quote!(#pat #guard => { #body })
            })
            .collect();
        quote!(match #scrutinee { #(#arms)* })
    }
}

/// `x = wait`, `x += wait`: an assignment whose right side is a wait.
fn assign_of(e: &Expr) -> Option<(&Expr, TokenStream, &Macro)> {
    match e {
        Expr::Assign(a) => suspension_of(&a.right).map(|m| (&*a.left, quote!(=), m)),
        Expr::Binary(b) if is_assign_op(&b.op) => {
            suspension_of(&b.right).map(|m| (&*b.left, b.op.to_token_stream(), m))
        }
        _ => None,
    }
}
fn is_assign_op(op: &syn::BinOp) -> bool {
    use syn::BinOp::*;
    matches!(
        op,
        AddAssign(_)
            | SubAssign(_)
            | MulAssign(_)
            | DivAssign(_)
            | RemAssign(_)
            | BitXorAssign(_)
            | BitAndAssign(_)
            | BitOrAssign(_)
            | ShlAssign(_)
            | ShrAssign(_)
    )
}

// ═══════════════════════════════════════════════════════════════ independence

/// The type a request expression names: `Price(sku)`, `Price { sku }`, `Now`.
fn request_type(e: &Expr) -> Option<TokenStream> {
    match e {
        Expr::Call(c) => match &*c.func {
            Expr::Path(p) => Some(p.path.to_token_stream()),
            _ => None,
        },
        Expr::Struct(s) => Some(s.path.to_token_stream()),
        Expr::Path(p) => Some(p.path.to_token_stream()),
        Expr::Paren(p) => request_type(&p.expr),
        _ => None,
    }
}
fn idents(ts: TokenStream, out: &mut BTreeSet<String>) {
    // allow(loop): the identifiers in a token tree, recursively.
    for t in ts {
        match t {
            TokenTree::Ident(i) => {
                out.insert(i.to_string());
            }
            TokenTree::Group(g) => idents(g.stream(), out),
            _ => {}
        }
    }
}

/// Independence is the default. Take the `let`s that follow one another, each bound to an
/// `ask!` or an `each!`, and that do not read each other's answers. The macro starts them
/// together, then waits for them in the order written. Plainly, the group cannot see which
/// answer arrived first. Algebraically, the group is a product, and a product has no
/// arrival order. The macro rewrites each group into `spawn!` and `wait!` before the
/// lowering.
struct Grouper {
    n: usize,
    errors: Vec<syn::Error>,
    desc: BTreeMap<String, String>,
    /// The plan's request and answer types: a fold's handle names them.
    req: Type,
    got: Type,
}
struct Member {
    stmt: Stmt,
    pat: Pat,
    names: Vec<String>,
    deps: BTreeSet<String>,
    each: bool,
    start: TokenStream,
    handle: TokenStream,
    desc: String,
    span: Span,
}
impl Grouper {
    fn member(&mut self, s: &Stmt) -> Option<Member> {
        let Stmt::Local(l) = s else { return None };
        let init = l.init.as_ref().filter(|i| i.diverge.is_none())?;
        let Expr::Macro(em) = &*init.expr else {
            return None;
        };
        let name = mac_name(&em.mac)?;
        let inner = match &l.pat {
            Pat::Type(pt) => &*pt.pat,
            p => p,
        };
        if !matches!(inner, Pat::Ident(i) if i.by_ref.is_none() && i.subpat.is_none()) {
            return None;
        }
        let span = em.mac.span();
        let (start, handle, desc, each) = match name.as_str() {
            "ask" => {
                let arg: Expr = em.mac.parse_body().ok()?;
                let rty = request_type(&arg)?;
                (
                    quote!(spawn!(#arg)),
                    quote!(::machines::nonblocking::experimental::Handle<#rty>),
                    format!("ask!({rty})"),
                    false,
                )
            }
            "each" => {
                let args = em
                    .mac
                    .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
                    .ok();
                let parts = args.filter(|a| a.len() == 2 || a.len() == 3).and_then(|a| {
                    let rty = match &a[1] {
                        Expr::Closure(c) => request_type(&c.body),
                        f @ Expr::Path(_) => request_type(f),
                        _ => None,
                    }?;
                    Some((a[0].clone(), a[1].clone(), rty, a.get(2).cloned()))
                });
                let Some((xs, f, rty, fold)) = parts else {
                    self.errors.push(syn::Error::new(
                        span,
                        "each!(xs, |x| Request(..)) or each!(xs, |x| Request(..), fold): a collection, a closure (or a \
                         constructor) giving one request per item, and perhaps a machine to read the answers",
                    ));
                    return None;
                };
                let spawned = quote!(::core::iter::IntoIterator::into_iter(#xs).map(#f).map(|__r| spawn!(__r)).collect());
                match fold {
                    None => (
                        spawned,
                        quote!(::std::vec::Vec<::machines::nonblocking::experimental::Handle<#rty>>),
                        format!("each!({rty})"),
                        true,
                    ),
                    Some(fold) => {
                        let Pat::Type(pt) = &l.pat else {
                            self.errors.push(syn::Error::new(
                                span,
                                "each!(.., fold) keeps the fold across waits: name what it answers, `let found: bool = each!(..)`",
                            ));
                            return None;
                        };
                        let (req, got, out) = (&self.req, &self.got, &pt.ty);
                        (
                            quote!(::machines::nonblocking::experimental::Folding::new(#spawned, #fold)),
                            quote!(::machines::nonblocking::experimental::Folding<#req, #got, #out>),
                            format!("each!({rty}) into a fold"),
                            true,
                        )
                    }
                }
            }
            _ => return None,
        };
        let mut deps = BTreeSet::new();
        idents(em.mac.tokens.clone(), &mut deps);
        Some(Member {
            stmt: s.clone(),
            pat: l.pat.clone(),
            names: pat_names(&l.pat),
            deps,
            each,
            start,
            handle,
            desc,
            span,
        })
    }
    fn flush(&mut self, seg: &mut Vec<Member>, out: &mut Vec<Stmt>) {
        let seg = std::mem::take(seg);
        if let [only] = seg.as_slice() {
            if !only.each {
                out.push(only.stmt.clone());
                return;
            }
        }
        let handles: Vec<Ident> = seg
            .iter()
            .map(|m| {
                self.n += 1;
                let h = format_ident!("__h{}", self.n);
                self.desc.insert(h.to_string(), m.desc.clone());
                h
            })
            .collect();
        // allow(loop): start every member of an independent group.
        for (m, h) in seg.iter().zip(&handles) {
            let (ty, start) = (&m.handle, &m.start);
            out.push(parse_quote!(let #h: #ty = #start;));
        }
        // allow(loop): then wait for each, in the order written.
        for (m, h) in seg.iter().zip(&handles) {
            let pat = &m.pat;
            let wait = quote_spanned!(m.span=> wait!(#h));
            out.push(parse_quote!(let #pat = #wait;));
        }
    }
}
impl VisitMut for Grouper {
    fn visit_block_mut(&mut self, b: &mut Block) {
        syn::visit_mut::visit_block_mut(self, b);
        let (mut out, mut seg, mut bound) = (Vec::new(), Vec::new(), BTreeSet::new());
        // allow(loop): group consecutive independent asks within a block.
        for s in std::mem::take(&mut b.stmts) {
            match self.member(&s) {
                Some(m) => {
                    if !m.deps.is_disjoint(&bound) {
                        self.flush(&mut seg, &mut out);
                        bound.clear();
                    }
                    bound.extend(m.names.iter().cloned());
                    seg.push(m);
                }
                None => {
                    self.flush(&mut seg, &mut out);
                    bound.clear();
                    out.push(s);
                }
            }
        }
        self.flush(&mut seg, &mut out);
        b.stmts = out;
    }
    fn visit_expr_closure_mut(&mut self, _: &mut syn::ExprClosure) {}
    fn visit_item_mut(&mut self, _: &mut syn::Item) {}
}

// ═══════════════════════════════════════════════════════════════ raw code

#[derive(Default)]
struct Raw {
    closures: usize,
    mentions: Vec<(String, Span)>,
    binds: Vec<(String, Span)>,
    errors: Vec<syn::Error>,
    returns: bool,
}
impl Raw {
    fn mac(&mut self, m: &Macro) -> Option<Expr> {
        let name = mac_name(m);
        match name.as_deref() {
            Some("spawn") => {
                let mut arg: Expr = match m.parse_body() {
                    Ok(a) => a,
                    Err(e) => {
                        self.errors.push(e);
                        return None;
                    }
                };
                self.visit_expr_mut(&mut arg);
                Some(parse_quote_spanned_expr(m.span(), quote!(__cx.spawn(#arg))))
            }
            Some("each") => {
                self.errors.push(syn::Error::new(
                    m.span(),
                    "`each!(xs, |x| Request(..))` is the value of a `let`: `let answers = each!(..);`",
                ));
                None
            }
            Some(n) if SUSPEND.contains(&n) => {
                let msg = if self.closures > 0 {
                    format!("`{n}!` cannot wait inside a closure: `spawn!` there, and `wait!` outside it")
                } else {
                    format!(
                        "`{n}!` waits only as a whole statement, a `let` value, a `match` scrutinee, a `return` value, \
                         or the right side of an assignment: bind it first, `let v = {n}!(..);`"
                    )
                };
                self.errors.push(syn::Error::new(m.span(), msg));
                None
            }
            _ => {
                self.scan(m.tokens.clone(), &mac_name(m).unwrap_or_default());
                None
            }
        }
    }
    /// A macro's tokens: the names it may read, and the waits it hides.
    fn scan(&mut self, ts: TokenStream, within: &str) {
        let toks: Vec<TokenTree> = ts.into_iter().collect();
        // allow(loop): scan a macro's tokens for names and hidden waits.
        for (i, t) in toks.iter().enumerate() {
            match t {
                TokenTree::Ident(id) => {
                    let s = id.to_string();
                    let bang =
                        matches!(toks.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!');
                    if bang && (SUSPEND.contains(&s.as_str()) || s == "spawn" || s == "each") {
                        self.errors.push(syn::Error::new(
                            id.span(),
                            format!("`{s}!` inside `{within}!` is not seen by the plan: bind it first, `let v = {s}!(..);`"),
                        ));
                    }
                    self.mentions.push((s, id.span()));
                }
                TokenTree::Group(g) => self.scan(g.stream(), within),
                TokenTree::Literal(l) => {
                    let s = l.to_string();
                    if s.starts_with('"') {
                        // `{name}` in a format string reads `name`.
                        s.split('{').skip(1).for_each(|part| {
                            let name: String = part
                                .chars()
                                .take_while(|c| c.is_alphanumeric() || *c == '_')
                                .collect();
                            if !name.is_empty() {
                                self.mentions.push((name, l.span()));
                            }
                        });
                    }
                }
                TokenTree::Punct(_) => {}
            }
        }
    }
}
/// Generated tokens, reported at the user's `span` (keeping their hygiene).
fn respan(ts: TokenStream, span: Span) -> TokenStream {
    ts.into_iter()
        .map(|t| match t {
            TokenTree::Group(g) => {
                let mut ng = Group::new(g.delimiter(), respan(g.stream(), span));
                ng.set_span(g.span().located_at(span));
                TokenTree::Group(ng)
            }
            mut t => {
                t.set_span(t.span().located_at(span));
                t
            }
        })
        .collect()
}
fn parse_quote_spanned_expr(span: Span, ts: TokenStream) -> Expr {
    let ts: TokenStream = ts
        .into_iter()
        .map(|mut t| {
            t.set_span(t.span().located_at(span));
            t
        })
        .collect();
    syn::parse2(ts).expect("generated expression")
}
impl VisitMut for Raw {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        match e {
            Expr::Closure(_) | Expr::Async(_) => {
                self.closures += 1;
                syn::visit_mut::visit_expr_mut(self, e);
                self.closures -= 1;
                return;
            }
            Expr::Return(r) if self.closures == 0 => {
                self.returns = true;
                if let Some(x) = &mut r.expr {
                    self.visit_expr_mut(x);
                }
                let v = r
                    .expr
                    .as_ref()
                    .map_or_else(|| quote!(()), |x| x.to_token_stream());
                *e = parse_quote!({ let __v = #v; __st.__at = u32::MAX; return ::core::option::Option::Some(__v); });
                return;
            }
            Expr::Try(t) if self.closures == 0 => {
                self.errors.push(syn::Error::new(
                    t.question_token.span,
                    "`?` in a plan: match on the result instead",
                ));
            }
            Expr::Macro(m) => {
                if let Some(new) = self.mac(&m.mac) {
                    *e = new;
                }
                return;
            }
            Expr::Path(p) if p.qself.is_none() => {
                if let Some(i) = p.path.get_ident() {
                    self.mentions.push((i.to_string(), i.span()));
                }
            }
            _ => {}
        }
        syn::visit_mut::visit_expr_mut(self, e);
    }
    fn visit_stmt_mut(&mut self, s: &mut Stmt) {
        if let Stmt::Macro(sm) = s {
            if let Some(new) = self.mac(&sm.mac) {
                *s = Stmt::Expr(new, sm.semi_token);
            }
            return;
        }
        syn::visit_mut::visit_stmt_mut(self, s);
    }
    fn visit_pat_ident_mut(&mut self, p: &mut syn::PatIdent) {
        self.binds.push((p.ident.to_string(), p.ident.span()));
        syn::visit_mut::visit_pat_ident_mut(self, p);
    }
    fn visit_item_mut(&mut self, _: &mut syn::Item) {}
}

// ═══════════════════════════════════════════════════════════════ the shadow

/// The body as written, with a value of its own type in place of each wait. The compiler
/// checks this copy, and nothing runs it.
struct Shadow<'a>(&'a Type);
impl VisitMut for Shadow<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        syn::visit_mut::visit_expr_mut(self, e);
        if let Expr::Macro(m) = e {
            if let Some(new) = self.mac(&m.mac) {
                *e = new;
            }
        }
    }
    fn visit_stmt_mut(&mut self, s: &mut Stmt) {
        if let Stmt::Macro(sm) = s {
            if let Some(new) = self.mac(&sm.mac) {
                *s = Stmt::Expr(new, sm.semi_token);
                return;
            }
        }
        syn::visit_mut::visit_stmt_mut(self, s);
    }
    fn visit_item_mut(&mut self, _: &mut syn::Item) {}
    /// `machines::nonblocking::experimental::Handle`, as the grouper writes it: the handle of
    /// the checked copy.
    fn visit_path_mut(&mut self, p: &mut syn::Path) {
        let names: Vec<String> = p.segments.iter().map(|s| s.ident.to_string()).collect();
        let at = names
            .windows(2)
            .position(|w| w[0] == "experimental" && ["Handle", "Folding"].contains(&w[1].as_str()));
        if let Some(i) = at {
            let mut segs: Vec<syn::PathSegment> = p.segments.iter().cloned().collect();
            segs.insert(i + 1, parse_quote!(__shadow));
            p.segments = segs.into_iter().collect();
        }
        syn::visit_mut::visit_path_mut(self, p);
    }
}
impl Shadow<'_> {
    fn mac(&mut self, m: &Macro) -> Option<Expr> {
        let _ = self.0;
        let span = m.span();
        let ts = match mac_name(m).as_deref()? {
            "spawn" => {
                let mut a: Expr = m.parse_body().ok()?;
                self.visit_expr_mut(&mut a);
                quote!(__cx.spawn(#a))
            }
            "ask" => {
                let mut a: Expr = m.parse_body().ok()?;
                self.visit_expr_mut(&mut a);
                quote!({ let __h = __cx.spawn(#a); ::machines::nonblocking::experimental::__shadow::wait(__h, &*__cx) })
            }
            "wait" => {
                let a: Expr = m.parse_body().ok()?;
                quote!(::machines::nonblocking::experimental::__shadow::wait(#a, &*__cx))
            }
            "first" => {
                let args: Vec<Expr> = m
                    .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
                    .ok()?
                    .into_iter()
                    .collect();
                let [a, b] = args.as_slice() else { return None };
                quote!(::machines::nonblocking::experimental::__shadow::first(#a, #b, &*__cx))
            }
            "call" => {
                let Expr::Call(c) = m.parse_body::<Expr>().ok()? else {
                    return None;
                };
                let Expr::Path(p) = &*c.func else { return None };
                let (callee, args) = (Callee::of(&p.path), c.args.iter());
                let (m, out) = (&callee.module, callee.says("Out"));
                let start = match &callee.args {
                    Some(a) => quote!(#m::__shadow::start::<#a>),
                    None => quote!(#m::__shadow::start),
                };
                quote!({ let _ = #start(#(#args),*); ::machines::nonblocking::experimental::__never::<#out>() })
            }
            _ => return None,
        };
        Some(parse_quote_spanned_expr(span, ts))
    }
}

// ═══════════════════════════════════════════════════════════════ the term

/// The body as written, run in direct style: each wait blocks and drives the world until
/// its answer is filed. No split, no state, no gotos: Rust's own control flow. The state
/// machine must agree with it under every schedule, and a test checks that for each plan.
struct Direct;
impl VisitMut for Direct {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        syn::visit_mut::visit_expr_mut(self, e);
        if let Expr::Macro(m) = e {
            if let Some(new) = self.mac(&m.mac) {
                *e = new;
            }
        }
    }
    fn visit_stmt_mut(&mut self, s: &mut Stmt) {
        if let Stmt::Macro(sm) = s {
            if let Some(new) = self.mac(&sm.mac) {
                *s = Stmt::Expr(new, sm.semi_token);
                return;
            }
        }
        syn::visit_mut::visit_stmt_mut(self, s);
    }
    fn visit_item_mut(&mut self, _: &mut syn::Item) {}
}
impl Direct {
    fn mac(&mut self, m: &Macro) -> Option<Expr> {
        let span = m.span();
        let ts = match mac_name(m).as_deref()? {
            "spawn" => {
                let mut a: Expr = m.parse_body().ok()?;
                self.visit_expr_mut(&mut a);
                quote!(__cx.spawn(#a))
            }
            "ask" => {
                let mut a: Expr = m.parse_body().ok()?;
                self.visit_expr_mut(&mut a);
                quote!({ let __h = __cx.spawn(#a); ::machines::nonblocking::experimental::__direct::wait(__h, __cx, &mut *__pump) })
            }
            "wait" => {
                let a: Expr = m.parse_body().ok()?;
                quote!(::machines::nonblocking::experimental::__direct::wait(#a, __cx, &mut *__pump))
            }
            "first" => {
                let args: Vec<Expr> = m
                    .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
                    .ok()?
                    .into_iter()
                    .collect();
                let [a, b] = args.as_slice() else { return None };
                quote!(::machines::nonblocking::experimental::__direct::first(#a, #b, __cx, &mut *__pump))
            }
            "call" => {
                let Expr::Call(c) = m.parse_body::<Expr>().ok()? else {
                    return None;
                };
                let Expr::Path(p) = &*c.func else { return None };
                let (callee, args) = (Callee::of(&p.path), c.args.iter());
                let f = callee.func("direct");
                quote!(#f(__cx, &mut *__pump, #(#args),*))
            }
            _ => return None,
        };
        Some(parse_quote_spanned_expr(span, ts))
    }
}

// ═══════════════════════════════════════════════════════════════ output

fn generate(pf: &PlanFn) -> TokenStream {
    let (impl_g, ty_g, where_c) = pf.generics.split_for_impl();
    let mut grouped = pf.body.clone();
    let mut grouper = Grouper {
        n: 0,
        errors: vec![],
        desc: BTreeMap::new(),
        req: pf.req.clone(),
        got: pf.got.clone(),
    };
    grouper.visit_block_mut(&mut grouped);
    let mut lw = Lw {
        pf,
        blocks: vec![Blk::default()],
        fields: vec![],
        user: BTreeMap::new(),
        gotos: vec![],
        subs: vec![],
        races: false,
        errors: grouper.errors,
        n: 0,
        hint: None,
        desc: grouper.desc,
    };
    let mut env = Env {
        block: 0,
        init: BTreeMap::new(),
        here: BTreeMap::new(),
        transient: BTreeSet::new(),
        lost: BTreeSet::new(),
    };
    // allow(loop): each parameter is a plan local of the first block.
    for (p, ty) in &pf.params {
        let field = lw.fresh(&p.to_string());
        lw.fields.push((field.clone(), ty.to_token_stream()));
        lw.user.insert(field.clone(), p.to_string());
        lw.blocks[0].init.insert(field.clone());
        env.init.insert(
            p.to_string(),
            Local {
                field,
                ty: ty.to_token_stream(),
            },
        );
    }
    let code = lw.stmts(&grouped.stmts, &Cont::Return, &mut env);
    lw.blocks[0].code = code;

    let shadow = {
        let mut body = grouped.clone();
        Shadow(&pf.got).visit_block_mut(&mut body);
        let (req, got, out) = (&pf.req, &pf.got, &pf.out);
        let params: Vec<_> = pf.params.iter().map(|(p, t)| quote!(mut #p: #t)).collect();
        quote!(
            /// The plan as written. The compiler checks it against handles that cannot be
            /// copied, and nothing runs it.
            #[doc(hidden)]
            pub mod __shadow {
                #![allow(unused, unused_mut, unreachable_code, clippy::all)]
                use super::*;
                use ::machines::nonblocking::experimental::__shadow::{Cx, Handle};
                pub fn start #impl_g (#(#params),*) #where_c {}
                fn body #impl_g (__cx: &mut Cx<#req, #got>, #(#params),*) -> #out #where_c #body
            }
        )
    };
    let direct = {
        let mut body = grouped.clone();
        Direct.visit_block_mut(&mut body);
        let (req, got, out) = (&pf.req, &pf.got, &pf.out);
        let params = pf.params.iter().map(|(p, t)| quote!(mut #p: #t));
        quote!(
            /// The plan as written, run in direct style: every wait blocks and drives the world
            /// (`machines::nonblocking::experimental::direct`). The term that `run` must agree with.
            #[allow(unused, unused_mut, unreachable_code, clippy::all)]
            pub fn direct #impl_g (
                __cx: &mut ::machines::nonblocking::experimental::Cx<#req, #got>,
                __pump: &mut dyn FnMut(&mut ::machines::nonblocking::experimental::Cx<#req, #got>) -> bool,
                #(#params),*
            ) -> #out #where_c #body
        )
    };
    if !lw.errors.is_empty() {
        let errs = lw.errors.iter().map(syn::Error::to_compile_error);
        return quote!(#(#errs)*);
    }

    // Liveness over the block graph: what a block reads, that it did not declare.
    let loads: Vec<BTreeSet<String>> = lw
        .blocks
        .iter()
        .map(|b| b.mentions.intersection(&b.init).cloned().collect())
        .collect();
    let mut live: Vec<BTreeSet<String>> = loads.clone();
    // allow(loop): liveness to a fixed point over the block graph.
    loop {
        let mut changed = false;
        // allow(loop): one backward pass over the blocks.
        for b in (0..lw.blocks.len()).rev() {
            let out: BTreeSet<String> = lw.blocks[b]
                .succ
                .iter()
                .flat_map(|s| live[*s].clone())
                .collect();
            let new: BTreeSet<String> = loads[b]
                .union(&out)
                .filter(|f| lw.blocks[b].init.contains(*f))
                .cloned()
                .collect();
            if new != live[b] {
                live[b] = new;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let ident = |s: &str| format_ident!("{}", s);
    let expansions: Vec<TokenStream> = lw
        .gotos
        .iter()
        .map(|g| {
            let to = Literal::u32_unsuffixed(g.to as u32);
            let back: Vec<_> = loads[g.from]
                .iter()
                .chain(g.here.iter())
                .filter(|f| live[g.to].contains(*f) && Some(*f) != g.store.as_ref())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(|f| {
                    let (fi, ui) = (ident(f), ident(&lw.user[f]));
                    quote!(__st.#fi = ::core::option::Option::Some(#ui);)
                })
                .collect();
            let store = g.store.as_ref().map(|f| {
                let fi = ident(f);
                quote!(__st.#fi = ::core::option::Option::Some(__v);)
            });
            quote!({ #(#back)* #store __st.__at = #to; continue '__run; })
        })
        .collect();
    let types: BTreeMap<&String, &TokenStream> = lw.fields.iter().map(|(f, t)| (f, t)).collect();
    let arms = lw.blocks.iter().enumerate().map(|(i, b)| {
        let id = Literal::u32_unsuffixed(i as u32);
        let guard = &b.guard;
        let loads = loads[i].iter().map(|f| {
            let (fi, ui, ty) = (ident(f), ident(&lw.user[f]), types[f]);
            let msg = format!("plan `{}`: `{}` was not kept", pf.name, lw.user[f]);
            quote!(let mut #ui: #ty = match __st.#fi.take() {
                ::core::option::Option::Some(v) => v,
                ::core::option::Option::None => unreachable!(#msg),
            };)
        });
        let code = replace_gotos(b.code.clone(), &expansions);
        quote!(#id => { #guard #(#loads)* #code })
    });

    // The plan's graph: from each place it waits, the places it can wait next.
    let waits: Vec<usize> = (0..lw.blocks.len())
        .filter(|&i| i == 0 || !lw.blocks[i].label.is_empty())
        .collect();
    let step_infos: Vec<TokenStream> = waits
        .iter()
        .map(|&s| {
            let (mut seen, mut stack, mut next, mut may_finish) = (BTreeSet::new(), vec![s], BTreeSet::new(), false);
            // allow(loop): a worklist over blocks that do not wait.
            while let Some(b) = stack.pop() {
                if !seen.insert(b) {
                    continue;
                }
                may_finish |= lw.blocks[b].returns;
                // allow(loop): the successors of a block.
                for &t in &lw.blocks[b].succ {
                    if lw.blocks[t].label.is_empty() {
                        stack.push(t);
                    } else {
                        next.insert(Literal::u32_unsuffixed(t as u32).to_string());
                    }
                }
            }
            let label = if s == 0 { "start".to_string() } else { lw.blocks[s].label.clone() };
            let id = Literal::u32_unsuffixed(s as u32);
            let next = next.iter().map(|n| n.parse::<TokenStream>().expect("a number"));
            quote!(::machines::nonblocking::experimental::StepInfo { id: #id, label: #label, next: &[#(#next),*], may_finish: #may_finish })
        })
        .collect();
    let at_arms: Vec<TokenStream> = waits
        .iter()
        .filter(|&&s| s != 0)
        .map(|&s| {
            let id = Literal::u32_unsuffixed(s as u32);
            let label = &lw.blocks[s].label;
            match &lw.blocks[s].sub {
                Some(f) => {
                    let f = ident(f);
                    quote!(#id => match &__st.#f {
                        ::core::option::Option::Some(c) => ::std::format!("{} > {}", #label, ::machines::nonblocking::experimental::Plan::at(&**c)),
                        ::core::option::Option::None => ::std::string::String::from(#label),
                    })
                }
                None => quote!(#id => ::std::string::String::from(#label)),
            }
        })
        .collect();

    let (name, vis, req, got, out) = (&pf.name, &pf.vis, &pf.req, &pf.got, &pf.out);
    let attrs = &pf.attrs;
    let fields = lw.fields.iter().map(|(f, t)| {
        let f = ident(f);
        quote!(pub #f: ::core::option::Option<#t>)
    });
    let params: Vec<_> = pf.params.iter().map(|(p, t)| quote!(#p: #t)).collect();
    let param_fields: BTreeSet<String> = pf.params.iter().map(|(p, _)| p.to_string()).collect();
    let inits = lw.fields.iter().map(|(f, _)| {
        let fi = ident(f);
        if param_fields.contains(f) {
            quote!(#fi: ::core::option::Option::Some(#fi))
        } else {
            quote!(#fi: ::core::option::Option::None)
        }
    });
    let own = quote!(::machines::nonblocking::experimental::__PlanContract);
    let contract = lw.subs.iter().fold(own, |acc, p| {
        let c = p.says("Contract");
        quote!(::machines::nonblocking::experimental::__Meet<#acc, #c>)
    });
    let own_races = if lw.races {
        quote!(::machines::nonblocking::experimental::Races)
    } else {
        quote!(::machines::nonblocking::experimental::Blind)
    };
    let races = lw.subs.iter().fold(own_races, |acc, p| {
        let r = p.says("Races");
        quote!(::machines::nonblocking::experimental::__Either<#acc, #r>)
    });
    // A generic plan's types are read through `Plan`; a plain one also has them by name.
    let aliases = pf.generics.params.is_empty().then(|| {
        quote!(
            /// What the plan answers.
            pub type Out = #out;
            /// What the plan needs of the order its answers arrive in.
            pub type Contract = #contract;
            /// Whether the plan, or a plan it calls, races (`first!`): then only a recorded
            /// run may run it.
            pub type Races = #races;
        )
    });
    let tys: Vec<&Ident> = pf.generics.type_params().map(|t| &t.ident).collect();
    let marker = (!tys.is_empty())
        .then(|| quote!(pub __ty: ::core::marker::PhantomData<fn() -> (#(#tys,)*)>,));
    let marker_init = (!tys.is_empty()).then(|| quote!(__ty: ::core::marker::PhantomData,));
    quote!(
        #(#attrs)*
        #[allow(non_snake_case)]
        #vis mod #name {
            #![allow(unused_mut, unused_variables, unused_braces, unreachable_code, unused_assignments, clippy::all)]
            use super::*;
            #aliases
            /// Where the plan is, and every value it keeps across a wait.
            #[derive(Clone, Debug)]
            pub struct State #impl_g #where_c { pub __at: u32, #(#fields,)* #marker }
            pub fn start #impl_g (#(#params),*) -> State #ty_g #where_c {
                State { __at: 0, #(#inits,)* #marker_init }
            }
            /// Run until the plan finishes (`Some`) or waits (`None`).
            pub fn run #impl_g (__st: &mut State #ty_g, __cx: &mut ::machines::nonblocking::experimental::Cx<#req, #got>) -> ::core::option::Option<#out> #where_c {
                // allow(loop): the generated `run`: dispatch on the current block until the plan waits or finishes.
                '__run: loop {
                    match __st.__at {
                        #(#arms)*
                        _ => return ::core::option::Option::None,
                    }
                }
            }
            /// Every place the plan can wait, and what can follow each.
            pub const STEPS: &[::machines::nonblocking::experimental::StepInfo] = &[#(#step_infos),*];
            /// Where the plan is, in the words of its source.
            pub fn at #impl_g (__st: &State #ty_g) -> ::std::string::String #where_c {
                match __st.__at {
                    0 => ::std::string::String::from("start"),
                    u32::MAX => ::std::string::String::from("done"),
                    #(#at_arms,)*
                    _ => ::std::string::String::from("running"),
                }
            }
            impl #impl_g ::machines::nonblocking::experimental::Plan for State #ty_g #where_c {
                type Req = #req;
                type Got = #got;
                type Out = #out;
                type Contract = #contract;
                type Races = #races;
                fn run(&mut self, cx: &mut ::machines::nonblocking::experimental::Cx<#req, #got>) -> ::core::option::Option<#out> {
                    run(self, cx)
                }
                fn at(&self) -> ::std::string::String {
                    at(self)
                }
                fn steps() -> &'static [::machines::nonblocking::experimental::StepInfo] {
                    STEPS
                }
            }
            #shadow
            #direct
        }
    )
}

fn replace_gotos(ts: TokenStream, expansions: &[TokenStream]) -> TokenStream {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut out = TokenStream::new();
    let mut i = 0;
    // allow(loop): rewrite each goto placeholder in a token stream.
    while i < toks.len() {
        if let (TokenTree::Ident(id), Some(TokenTree::Punct(p)), Some(TokenTree::Group(g))) =
            (&toks[i], toks.get(i + 1), toks.get(i + 2))
        {
            if id == "__plan_goto" && p.as_char() == '!' {
                let n: usize = g.stream().to_string().trim().parse().expect("goto id");
                out.extend(expansions[n].clone());
                i += 3;
                continue;
            }
        }
        match &toks[i] {
            TokenTree::Group(g) => {
                let mut ng = Group::new(g.delimiter(), replace_gotos(g.stream(), expansions));
                ng.set_span(g.span());
                out.extend([TokenTree::Group(ng)]);
            }
            t => out.extend([t.clone()]),
        }
        i += 1;
    }
    let _ = Delimiter::None;
    out
}
