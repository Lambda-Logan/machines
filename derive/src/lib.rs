//! The derive macros of the `machines` crate: `Recursive`, `recursive_family`, `Wysiwyg`
//! and `Finite`.
//!
//! * `#[derive(Recursive)]` on one enum gives that enum a pattern functor and a fold
//!   driver. A fold over the tree then requires no recursion written by hand.
//! * `#[recursive_family]` on a module of exactly two enums gives the same for two sorts
//!   that name each other.
//! * `#[derive(Wysiwyg)]` marks a type whose value shows nothing but its fields.
//! * `#[derive(Finite)]` numbers the variants of a fieldless enum.
//!
//! ## `#[derive(Recursive)]`, borrowed form
//!
//! The generated `fold` takes `&self`, so the tree survives the fold. Payloads reach the
//! algebra as `&'a P`. The derive adds no bound at all: no `Clone` bound, and no `Comonoid`
//! bound. A `Comonoid` type can copy a value on purpose. Plainly, the fold copies no payload
//! on the reader's behalf. Algebraically, Rust is affine: a value may be dropped, and it may
//! not be copied for free. So duplication is the algebra's decision at the leaf, and it
//! costs only when the algebra keeps a payload.
//!
//! A hole is any single-argument wrapper chain that ends in the enum's own name:
//! `Box<Expr>` or `Vec<Box<Expr>>` inside `enum Expr`. Write the name: `Self` is not read
//! as a child.
//! `machines::cata::Holes` resolves the chain. A custom owning pointer with a `Holes` impl
//! works as a plain field, and it needs no attribute. If a wrapper lacks an impl the
//! generated code needs, the compiler names the missing trait.
//!
//! Four attributes change how the classifier reads a field:
//!
//! * `#[recursive(hole)]` marks an opaque field type that does not name the enum, such as
//!   a handle or a newtyped id.
//! * `#[recursive(hole = "Vec<Box<Expr>>")]` names the de-aliased type of such a field.
//! * `#[recursive(payload)]` marks a field as a payload, and it silences the positivity
//!   warning.
//! * `#[recursive(scope)]` marks a hole that the driver brackets with a scope guard.
//!
//! One attribute can hold more than one mark, separated by commas: `#[recursive(hole,
//! scope)]`. The derive rejects an unknown mark, a bad value, and two marks of one group on
//! one field. A field takes one of `hole`, `hole = ".."` and `payload`. A scope mark needs a
//! hole.
//!
//! The derive rejects a field that names the enum where it sees no hole, such as
//! `HashMap<K, Box<Expr>>`, `(Box<Expr>, u8)` or `[Box<Expr>; 2]`. Every fold skips such a
//! field. Hold the children in a hole, or mark the field `#[recursive(payload)]`.
//!
//! A shared-arena handle does not fit `Holes` at all. Read the owning-against-denoting note
//! on that trait, and write `Recursive` by hand. The worked witness is
//! [`examples/arena.rs`](https://github.com/Lambda-Logan/machines/blob/main/examples/arena.rs).
//!
//! The wrapper-chain classifier walks `syn::Type` by plain recursion.
//!
//! ## Limits
//!
//! The consuming face needs every hole container to be a `Box`, a `Vec`, an `Option` or a
//! `Thunk`. A tree held through any other wrapper (`Rc`, `Arc`, a pointer of the reader's
//! own) folds on the borrowed face alone. No `#[recursive(movable)]` attribute exists yet,
//! so the derive emits no consuming machinery for such a wrapper. The sign of this limit is
//! `E0599`: the compiler reports that the type has no method named `into_fold`. The derive
//! left the consuming driver out. The gate works as designed, and this is not a defect.
//!
//! The consuming face also needs a tree type that does not implement `Drop`. The limits of
//! `#[recursive_family]` are on that macro's own page.

// A proc-macro reads syn's trees with std's iterators and holds them in std's collections
// (syn's `Punctuated`, `Vec`s of fields), at compile time; the code it generates is linted
// where it lands.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::ext::IdentExt;
use syn::{parse_macro_input, parse_quote, Data, DeriveInput, Fields, Type};

/// The path every expansion names the library by.
///
/// One path serves: `::machines`. An earlier version of this crate read the path from the
/// user's `Cargo.toml`. A crate then had two libraries to choose between: this one, and the
/// former `ztd` crate. The expansion had to name whichever of the two the user depended
/// on. The former `ztd` crate is now this library's own `mtd` module, so the choice is gone.
#[allow(non_upper_case_globals)]
const AC: Krate = Krate;
struct Krate;
impl quote::ToTokens for Krate {
    fn to_tokens(&self, out: &mut proc_macro2::TokenStream) {
        out.extend(quote!(::machines));
    }
}

enum Shape {
    /// A wrapper chain, outermost first. Each pair is a container type and an element type.
    Chain(Vec<(Type, Type)>),
    Bare, // literal Self: illegal in an enum field, reported
    Payload,
}

/// Reads one field's type as a wrapper chain that ends in the enum's name (`me`), as the
/// bare name, or as a payload.
///
/// The walk is three cases deep and it recurses directly. It used the library's own
/// `machines::cata::Recursor`, which made this proc-macro depend on the
/// library. Then the library cannot depend on this crate, so it cannot re-export these
/// macros behind a feature. A plain function costs the demonstration and buys the
/// re-export.
fn classify(me: &syn::Ident, node: &Type) -> Shape {
    match node {
        Type::Path(tp) => {
            if tp.qself.is_none() && tp.path.segments.len() == 1 && tp.path.segments[0].ident == *me
            {
                return Shape::Bare;
            }
            let Some(seg) = tp.path.segments.last() else {
                return Shape::Payload;
            };
            let syn::PathArguments::AngleBracketed(args) = &seg.arguments else {
                return Shape::Payload;
            };
            let mut inner_tys = args.args.iter().filter_map(|a| match a {
                syn::GenericArgument::Type(t) => Some(t),
                _ => None,
            });
            let (Some(inner), None) = (inner_tys.next(), inner_tys.next()) else {
                return Shape::Payload;
            };
            match classify(me, inner) {
                Shape::Bare => Shape::Chain(vec![(node.clone(), inner.clone())]),
                Shape::Chain(mut c) => {
                    c.insert(0, (node.clone(), inner.clone()));
                    Shape::Chain(c)
                }
                Shape::Payload => Shape::Payload,
            }
        }
        Type::Paren(p) => classify(me, &p.elem),
        Type::Group(g) => classify(me, &g.elem),
        _ => Shape::Payload,
    }
}

/// Whether a type's tokens name `me` anywhere, at any depth.
fn mentions(ts: &proc_macro2::TokenStream, me: &syn::Ident) -> bool {
    ts.clone().into_iter().any(|tt| match tt {
        proc_macro2::TokenTree::Ident(i) => i == *me,
        proc_macro2::TokenTree::Group(g) => mentions(&g.stream(), me),
        _ => false,
    })
}

/// Whether a type names `me` outside every trait object (`dyn Trait`). The test reads the
/// structure of the type, so a path such as `dynamic::Map<K, V>` is not a trait object.
fn named_outside_dyn(ty: &Type, me: &syn::Ident) -> bool {
    let path = |p: &syn::Path| {
        p.segments.iter().any(|s| {
            s.ident == *me
                || match &s.arguments {
                    syn::PathArguments::None => false,
                    syn::PathArguments::AngleBracketed(a) => a.args.iter().any(|g| match g {
                        syn::GenericArgument::Type(t) => named_outside_dyn(t, me),
                        syn::GenericArgument::AssocType(a) => {
                            named_outside_dyn(&a.ty, me)
                                || a.generics.as_ref().is_some_and(|g| mentions(&quote!(#g), me))
                        }
                        other => mentions(&quote!(#other), me),
                    }),
                    syn::PathArguments::Parenthesized(a) => {
                        a.inputs.iter().any(|t| named_outside_dyn(t, me))
                            || matches!(&a.output, syn::ReturnType::Type(_, t) if named_outside_dyn(t, me))
                    }
                }
        })
    };
    match ty {
        Type::TraitObject(_) | Type::ImplTrait(_) => false,
        Type::Path(p) => {
            p.qself
                .as_ref()
                .is_some_and(|q| named_outside_dyn(&q.ty, me))
                || path(&p.path)
        }
        Type::Reference(r) => named_outside_dyn(&r.elem, me),
        Type::Ptr(r) => named_outside_dyn(&r.elem, me),
        Type::Slice(s) => named_outside_dyn(&s.elem, me),
        Type::Array(a) => {
            let len = &a.len;
            named_outside_dyn(&a.elem, me) || mentions(&quote!(#len), me)
        }
        Type::Paren(p) => named_outside_dyn(&p.elem, me),
        Type::Group(g) => named_outside_dyn(&g.elem, me),
        Type::Tuple(t) => t.elems.iter().any(|t| named_outside_dyn(t, me)),
        Type::BareFn(f) => {
            f.inputs.iter().any(|a| named_outside_dyn(&a.ty, me))
                || matches!(&f.output, syn::ReturnType::Type(_, t) if named_outside_dyn(t, me))
        }
        other => mentions(&quote!(#other), me),
    }
}

/// The error for a field that names a sort where the classifier sees no hole. Every fold
/// skips such a field, so both macros refuse it.
fn unseen_children(ty: &Type, sort: &syn::Ident) -> syn::Error {
    syn::Error::new_spanned(
        ty,
        format!(
            "`{sort}` is held here in a container the macro cannot see into, so every fold \
             skips these children. A hole is a chain of one-parameter wrappers that ends in \
             `{sort}`, such as `Box<{sort}>`, `Vec<{sort}>` or `Option<Box<{sort}>>`. A tuple, \
             an array and a map are not such wrappers. A map gives its children in no order, \
             and a tree fold needs an order that the macro does not check yet. For a map, \
             hold the keys in a `Vec<K>` field and the children in a `Vec<{sort}>` field. Or \
             give the container a `Holes` impl and mark the field `#[recursive(hole)]`. Or \
             mark the field `#[recursive(payload)]` if it is data, not structure"
        ),
    )
}

/// How a `#[recursive(..)]` mark tells the macro to read a field.
enum Kind {
    /// `hole`: an opaque field type is a hole.
    Hole,
    /// `hole = "Type"`: the field is a hole, and the string names its de-aliased type.
    HoleVia(Box<Type>),
    /// `payload`: the field is data.
    Payload,
}

/// Whether the driver brackets a hole with a scope guard.
#[derive(Clone, Copy, PartialEq, Default)]
enum Guard {
    /// No guard.
    #[default]
    Plain,
    /// `scope`: a guard.
    Scope,
    /// `scope_prev`: a guard whose frame reads the folded value of the preceding field.
    ScopePrev,
}

/// The `#[recursive(..)]` marks of one field.
#[derive(Default)]
struct Marks {
    /// `hole`, `hole = "Type"` or `payload`. With none, the classifier reads the field.
    kind: Option<Kind>,
    /// `scope` or `scope_prev`.
    scope: Guard,
}

/// The macro that reads a mark. Each macro takes a part of the one grammar.
#[derive(Clone, Copy, PartialEq)]
enum Site {
    /// `#[derive(Recursive)]`: no `scope_prev`.
    Derive,
    /// `#[recursive_family]`: no `hole = "Type"`.
    Family,
}

/// The grammar of a mark, for the diagnostics.
const MARKS: &str = "a mark is `hole`, `hole = \"Type\"`, `payload`, `scope` or `scope_prev`, \
                     and marks in one attribute are separated by commas";

/// Joins a list of errors into one, so that the compiler reports each of them.
fn joined(errors: Vec<syn::Error>) -> Option<syn::Error> {
    errors.into_iter().reduce(|mut all, e| {
        all.combine(e);
        all
    })
}

/// Reads the `#[recursive(..)]` marks of one field.
///
/// Both macros read a mark with this one grammar. The function rejects an unknown key, a
/// bad value and an empty list. It also rejects a mark that the macro at `site` does not
/// take, and a second mark of one group. It reports every bad attribute, and not the first
/// alone.
fn read_marks(attrs: &[syn::Attribute], site: Site) -> syn::Result<Marks> {
    let mut marks = Marks::default();
    let mut errors = Vec::new();
    // allow(loop): each `#[recursive]` attribute adds its marks, or one error.
    for a in attrs.iter().filter(|a| a.path().is_ident("recursive")) {
        if matches!(&a.meta, syn::Meta::List(l) if l.tokens.is_empty()) {
            errors.push(syn::Error::new_spanned(
                a,
                format!("this attribute holds no mark: {MARKS}"),
            ));
            continue;
        }
        let read = a.parse_nested_meta(|meta| {
            let key = meta
                .path
                .get_ident()
                .map(|i| i.to_string())
                .unwrap_or_default();
            let kind = match key.as_str() {
                "hole" if meta.input.peek(syn::Token![=]) => {
                    if site == Site::Family {
                        return Err(meta.error(
                            "`hole = \"Type\"` is a mark of `#[derive(Recursive)]` alone. \
                             In a family, mark the field `#[recursive(hole)]`",
                        ));
                    }
                    let value: syn::Expr = meta.value()?.parse()?;
                    let syn::Expr::Lit(syn::ExprLit {
                        lit: syn::Lit::Str(s),
                        ..
                    }) = &value
                    else {
                        return Err(syn::Error::new_spanned(
                            &value,
                            "`hole = \"Type\"` takes the type as a string, such as \
                             `hole = \"Vec<Box<Expr>>\"`",
                        ));
                    };
                    let ty = s.parse::<Type>().map_err(|_| {
                        syn::Error::new_spanned(s, "`hole = \"Type\"`: this string is not a type")
                    })?;
                    Some(Kind::HoleVia(Box::new(ty)))
                }
                "hole" => Some(Kind::Hole),
                "payload" => Some(Kind::Payload),
                "scope" => None,
                "scope_prev" if site == Site::Derive => {
                    return Err(meta.error(
                        "`scope_prev` is a mark of `#[recursive_family]` alone. Mark the field \
                         `#[recursive(scope)]`",
                    ));
                }
                "scope_prev" => None,
                _ => return Err(meta.error(format!("unknown mark: {MARKS}"))),
            };
            // A mark other than `hole = "Type"` takes no value.
            if !meta.input.is_empty() && !meta.input.peek(syn::Token![,]) {
                return Err(meta.error(format!("`{key}` takes no value: {MARKS}")));
            }
            match kind {
                Some(k) => {
                    if marks.kind.is_some() {
                        return Err(meta.error(
                            "a field takes one of `hole`, `hole = \"Type\"` and `payload`, \
                             and it takes it once",
                        ));
                    }
                    marks.kind = Some(k);
                }
                None => {
                    if marks.scope != Guard::Plain {
                        return Err(meta.error(
                            "a field takes one of `scope` and `scope_prev`, and it takes it once",
                        ));
                    }
                    marks.scope = if key == "scope" {
                        Guard::Scope
                    } else {
                        Guard::ScopePrev
                    };
                }
            }
            Ok(())
        });
        if let Err(e) = read {
            errors.push(e);
        }
    }
    match joined(errors) {
        Some(e) => Err(e),
        None => Ok(marks),
    }
}

/// Rejects a `#[recursive(..)]` mark outside a field. On an enum or a variant, a mark has
/// no meaning.
fn stray_marks(attrs: &[syn::Attribute], errors: &mut Vec<syn::Error>) {
    errors.extend(
        attrs
            .iter()
            .filter(|a| a.path().is_ident("recursive"))
            .map(|a| {
                syn::Error::new_spanned(
                    a,
                    "a `#[recursive(..)]` mark goes on a field. On an enum or a variant, it \
                     has no meaning",
                )
            }),
    );
}

/// The error for a scope mark on a field that is not a hole. The guard brackets the fold of
/// a hole, so on a payload the mark has no meaning.
fn scope_on_payload(ty: &Type) -> syn::Error {
    syn::Error::new_spanned(
        ty,
        "`scope` and `scope_prev` mark a hole, and this field is a payload. Remove the mark, \
         or make the field a hole",
    )
}

/// The layer type of a hole: nested `<W as Holes<E>>::Mapped<..>` projections.
fn mapped_ty(chain: &[(Type, Type)]) -> proc_macro2::TokenStream {
    match chain {
        [] => quote!(__MachinesT),
        [(w, e), rest @ ..] => {
            let inner = mapped_ty(rest);
            quote!(<#w as #AC::cata::Hole<#e>>::Mapped<#inner>)
        }
    }
}

/// The code of a borrowed fold: nested `try_map_ref` calls. The innermost call recurses,
/// and it checks for absorption.
fn map_expr(chain: &[(Type, Type)], recv: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    match chain {
        [] => quote! {
            match self_fold(alg, env, #recv) {
                ::core::ops::ControlFlow::Break(__x) => ::core::ops::ControlFlow::Break(__x),
                ::core::ops::ControlFlow::Continue(__v) => {
                    if alg.absorbing(&__v) {
                        ::core::ops::ControlFlow::Break(__v)
                    } else {
                        ::core::ops::ControlFlow::Continue(__v)
                    }
                }
            }
        },
        [(w, e), rest @ ..] => {
            let inner = map_expr(rest, quote!(__c));
            quote!(<#w as #AC::cata::Holes<#e>>::try_map_ref(#recv, &|__c| #inner))
        }
    }
}

/// The code of an unzip: nested `unzip_with` calls. The innermost splitter is the identity
/// on the pair.
fn unzip_expr(chain: &[(Type, Type)], recv: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    match chain {
        [] => quote!(#recv),
        [(w, e), rest @ ..] => {
            let inner = unzip_expr(rest, quote!(__p));
            quote!(<#w as #AC::cata::Hole<#e>>::unzip_with(#recv, &|__p| #inner))
        }
    }
}

/// The code of a consuming fold with absorption: nested `try_map_move` calls.
fn try_move_expr(
    chain: &[(Type, Type)],
    recv: proc_macro2::TokenStream,
) -> proc_macro2::TokenStream {
    match chain {
        [] => quote! {
            match self_fold(alg, env, #recv) {
                ::core::ops::ControlFlow::Break(__x) => ::core::ops::ControlFlow::Break(__x),
                ::core::ops::ControlFlow::Continue(__v) => {
                    if alg.absorbing(&__v) {
                        ::core::ops::ControlFlow::Break(__v)
                    } else {
                        ::core::ops::ControlFlow::Continue(__v)
                    }
                }
            }
        },
        [(w, e), rest @ ..] => {
            let inner = try_move_expr(rest, quote!(__c));
            quote!(<#w as #AC::cata::HolesMove<#e>>::try_map_move(#recv, &|__c| #inner))
        }
    }
}

/// The code of an embed: it rebuilds the original field type from `Mapped<Self>`. It wraps
/// at each collapsing level, and it maps through a `Vec` shape and an `Option` shape.
fn wrap_expr(chain: &[(Type, Type)], recv: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    match chain {
        [] => recv,
        [(w, e), rest @ ..] => {
            let ident = if let Type::Path(tp) = w {
                tp.path.segments.last().map(|s| s.ident.to_string())
            } else {
                None
            };
            match ident.as_deref() {
                Some("Vec") => {
                    let inner = wrap_expr(rest, quote!(__x));
                    quote!(<#w as #AC::cata::HolesWrap<#e>>::wrap(
                        #AC::data::MapFn::fmap(#recv, |__x| #inner)))
                }
                Some("Option") => {
                    let inner = wrap_expr(rest, quote!(__x));
                    quote!(<#w as #AC::cata::HolesWrap<#e>>::wrap(
                        #recv.map(|__x| #inner)))
                }
                _ => {
                    // collapsing (Box/Thunk/custom): Mapped is the inner Mapped
                    let inner = wrap_expr(rest, recv);
                    quote!(<#w as #AC::cata::HolesWrap<#e>>::wrap(#inner))
                }
            }
        }
    }
}

/// The code of a scoped fold: nested `try_map_ref` calls. The recursion reborrows
/// `&mut env`.
fn try_map_scoped(
    chain: &[(Type, Type)],
    recv: proc_macro2::TokenStream,
) -> proc_macro2::TokenStream {
    match chain {
        [] => quote! {
            match self_fold(alg, &mut *env, #recv) {
                ::core::ops::ControlFlow::Break(__x) => ::core::ops::ControlFlow::Break(__x),
                ::core::ops::ControlFlow::Continue(__v) => {
                    if alg.absorbing(&__v) {
                        ::core::ops::ControlFlow::Break(__v)
                    } else {
                        ::core::ops::ControlFlow::Continue(__v)
                    }
                }
            }
        },
        // The environment is the state each child's call is handed (`env`, rebound), since
        // the closure is `Fn`.
        [(w, e), rest @ ..] => {
            let inner = try_map_scoped(rest, quote!(__c));
            quote!(<#w as #AC::cata::Holes<#e>>::map_ref_until_with(#recv, &mut *env, &|env, __c| #inner))
        }
    }
}

/// Derive `machines::cata::Recursive` for one recursive enum: a fold over the tree, with no
/// recursion written by hand.
///
/// The derive emits a pattern functor for the enum, and one fold driver per face. `fold`
/// borrows the tree. `fold_in` borrows it and carries a scoped environment. `into_fold`
/// consumes it. The crate's own page states which face a given tree gets, which attributes
/// mark a field, and what the consuming face needs.
///
/// The generated items have generic parameters of their own. Each name starts with
/// `__Machines`, and each lifetime with `'__machines`. So a parameter of the enum, such as
/// `T`, `A` or `Env`, does not clash with them. Each generated public item has a short doc,
/// so the output is clean under `#![deny(missing_docs)]`.
///
/// # Examples
/// `machines::cata` holds the worked examples.
/// [`examples/arena.rs`](https://github.com/Lambda-Logan/machines/blob/main/examples/arena.rs)
/// writes the trait by hand, for a tree whose holes are arena handles.
///
/// # Limits
/// A recursive field sits behind a pointer or a container that implements
/// `machines::cata::Holes`. The derive rejects a field whose type is the enum itself.
///
/// The derive rejects a lifetime parameter on the enum, by design.
#[proc_macro_derive(Recursive, attributes(recursive))]
pub fn derive_recursive(input: TokenStream) -> TokenStream {
    let ast = parse_macro_input!(input as DeriveInput);
    expand_recursive(ast).into()
}

fn expand_recursive(ast: DeriveInput) -> proc_macro2::TokenStream {
    let name = &ast.ident;
    let vis = &ast.vis;
    if ast.generics.lifetimes().next().is_some() {
        return syn::Error::new_spanned(
            &ast.generics,
            "derive(Recursive) does not support a lifetime parameter: the consuming fold \
             needs the enum to be 'static, and Rust cannot state a bounded higher-ranked \
             lifetime. For a tree that borrows, write the `Recursive` impl by hand",
        )
        .to_compile_error();
    }
    if ast.generics.const_params().next().is_some() {
        return syn::Error::new_spanned(&ast.generics, "const generics unsupported (v1)")
            .to_compile_error();
    }
    let (impl_g, ty_g, where_c) = ast.generics.split_for_impl();
    let ep: Vec<_> = ast
        .generics
        .type_params()
        .map(|p| p.ident.clone())
        .collect();
    // The enum's parameters with their bounds, for the generated enums. A default such as
    // `T = u32` is left out: a defaulted parameter must be last, and `__MachinesT` follows.
    let epb: Vec<_> = ast
        .generics
        .type_params()
        .map(|p| syn::TypeParam {
            eq_token: None,
            default: None,
            ..p.clone()
        })
        .collect();
    // inner fns: bare params, ALL bounds in where — one location per param
    let ep_bounds: Vec<_> = ast
        .generics
        .type_params()
        .filter(|p| !p.bounds.is_empty())
        .map(|p| {
            let (id, b) = (&p.ident, &p.bounds);
            quote!(#id: #b,)
        })
        .collect();
    let impl_g_env = quote!(<#(#ep,)* __MachinesEnv, __MachinesAlg>);
    // the biased split's HRTB needs every enum param 'static (the same
    // bounded-HRTB wall, now visible through generics) — stated at the
    // RecursiveOwned impl, where where-clauses may exceed the trait's
    let owned_where = {
        // Each predicate with its own comma: the user's clause may end in a comma.
        let user = ast.generics.where_clause.as_ref().map(|w| {
            let p = w.predicates.iter();
            quote!(#(#p,)*)
        });
        if ep.is_empty() && user.is_none() {
            quote!()
        } else {
            quote!(where #user #(#ep: 'static,)*)
        }
    };
    let layer_decl = |hp: bool| {
        if hp {
            quote!(<'__machines_a, #(#epb,)* __MachinesT>)
        } else {
            quote!(<#(#epb,)* __MachinesT>)
        }
    };
    let impl_g_env_scoped = quote!(<#(#ep,)* __MachinesEnv, __MachinesAlg>);
    let inner_where = match &ast.generics.where_clause {
        Some(w) => {
            let preds = w.predicates.iter();
            quote!(#(#preds,)* #(#ep_bounds)*)
        }
        None => quote!(#(#ep_bounds)*),
    };
    let inner_where_owned = quote!(#inner_where #(#ep: 'static,)*);
    // GAT sharp edge: `Self: 'a` does not decompose for impl-assoc WF;
    // the outlives must be written (and is then accepted as implied)
    let gat_where = if ep.is_empty() {
        quote!()
    } else {
        quote!(where #(#ep: '__machines_a,)*)
    };
    let layer = format_ident!("{}Layer", name);
    let owned = format_ident!("{}LayerOwned", name);
    let Data::Enum(en) = &ast.data else {
        return syn::Error::new_spanned(&ast, "derive(Recursive): enums only").to_compile_error();
    };

    let mut layer_variants = Vec::new();
    let mut owned_variants = Vec::new();
    let mut unzip_arms = Vec::new();
    let mut fold_arms = Vec::new();
    let mut scoped_arms = Vec::new();
    let mut into_arms = Vec::new();
    let mut embed_arms = Vec::new();
    let mut split_arms = Vec::new();
    let mut hole_count = 0usize;
    // v1 gate: consuming machinery only when every wrapper is known-movable.
    // (Shared/memoized containers rightly lack HolesMove; unknown custom
    // containers wait for the #[recursive(movable)] escape hatch.)
    let mut movable = true;
    // borrowed `fold` is generated only when no chain contains a Thunk:
    // Thunk grants no borrowed forcing (a forced husk would panic on
    // refold) — codata IRs are consuming-only.
    let mut borrowable = true;
    let mut has_payload = false;
    let mut any_scoped = false;
    let mut positivity_suspects: Vec<proc_macro2::Span> = Vec::new();

    // Every bad mark and every refused field, so that the compiler reports each of them.
    let mut errors: Vec<syn::Error> = Vec::new();
    stray_marks(&ast.attrs, &mut errors);

    // allow(loop): one pass over the variants fills the lists of generated code together.
    for v in &en.variants {
        let vname = &v.ident;
        stray_marks(&v.attrs, &mut errors);
        let (fields_vec, braces): (Vec<&syn::Field>, bool) = match &v.fields {
            Fields::Unnamed(f) => (f.unnamed.iter().collect(), false),
            Fields::Named(f) => (f.named.iter().collect(), true),
            Fields::Unit => {
                let layer_doc = format!("The layer of `{name}::{vname}`.");
                let owned_doc = format!("The owned layer of `{name}::{vname}`.");
                layer_variants.push(quote! { #[doc = #layer_doc] #vname });
                owned_variants.push(quote! { #[doc = #owned_doc] #vname });
                unzip_arms.push(quote! { #layer::#vname => (#layer::#vname, #layer::#vname) });
                fold_arms.push(quote! {
                    #name::#vname => ::core::ops::ControlFlow::Continue(
                        alg.reduce(env, #layer::#vname))
                });
                scoped_arms.push(quote! {
                    #name::#vname => ::core::ops::ControlFlow::Continue(
                        alg.reduce(&*env, #layer::#vname))
                });
                into_arms.push(quote! {
                    #name::#vname => ::core::ops::ControlFlow::Continue(
                        alg.reduce(env, #owned::#vname))
                });
                embed_arms.push(quote! { #owned::#vname => #name::#vname });
                split_arms.push(quote! {
                    #owned::#vname => {
                        let __o = k(#layer::#vname);
                        (#owned::#vname, __o)
                    }
                });
                continue;
            }
        };

        // field-level escape hatches: #[recursive(hole)] forces a depth-1
        // hole whose container is the LITERAL field type — the generated
        // `<FieldTy as Hole<Enum>>::…` paths let rustc resolve aliases the
        // token-level classifier cannot see. #[recursive(hole = "Vec<Box<Expr>>")]
        // claims a de-aliased type; nominal equality makes the generated
        // trait paths line up with the real field. #[recursive(payload)] forces
        // payload (e.g. quoted/unevaluated subtrees that are data, not
        // structure).
        let marks: Vec<Marks> = fields_vec
            .iter()
            .map(|f| {
                read_marks(&f.attrs, Site::Derive).unwrap_or_else(|e| {
                    errors.push(e);
                    Marks::default()
                })
            })
            .collect();
        let info: Vec<(Shape, &Type)> = fields_vec
            .iter()
            .zip(&marks)
            .map(|(f, m)| {
                let ty_of_field = &f.ty;
                let shape = match &m.kind {
                    Some(Kind::HoleVia(claimed)) => match classify(name, claimed) {
                        Shape::Chain(c) => Shape::Chain(c),
                        _ => {
                            errors.push(syn::Error::new_spanned(
                                &f.ty,
                                "hole = \"…\": claimed type is not a hole chain",
                            ));
                            Shape::Payload
                        }
                    },
                    Some(Kind::Hole) => {
                        let me: Type = parse_quote!(#name #ty_g);
                        Shape::Chain(vec![(f.ty.clone(), me)])
                    }
                    Some(Kind::Payload) => Shape::Payload,
                    None => classify(name, &f.ty),
                };
                // A field marked `#[recursive(payload)]` is the user's word that it is data:
                // no check and no warning.
                if m.kind.is_none() && matches!(shape, Shape::Payload) {
                    if named_outside_dyn(ty_of_field, name) {
                        // Every fold skips such a field, so the derive refuses it.
                        errors.push(unseen_children(&f.ty, name));
                    } else if mentions(&quote!(#ty_of_field), name) {
                        // The enum is named only inside a trait object. That field is the
                        // positivity check's.
                        positivity_suspects.push(syn::spanned::Spanned::span(&f.ty));
                    }
                }
                if m.scope != Guard::Plain && matches!(shape, Shape::Payload) {
                    errors.push(scope_on_payload(&f.ty));
                }
                (shape, &f.ty)
            })
            .collect();
        // Only PLAIN-forced holes bypass the
        // whitelist — and they bypass it CONSERVATIVELY. An opted-in hole
        // has an unknown container, and the stated policy (consuming only
        // when known-movable) applies to it most of all: shared handles
        // (arena indices, Arc) must not be forced to supply `HolesMove`.
        // Via-form and scoped fields have real container chains; the
        // whitelist judges those like any other field (fixes the latent
        // scope-skip in the same stroke).
        let plain_forced: Vec<bool> = marks
            .iter()
            .map(|m| matches!(m.kind, Some(Kind::Hole)))
            .collect();
        let scoped_fields: Vec<bool> = marks.iter().map(|m| m.scope == Guard::Scope).collect();
        if scoped_fields.iter().any(|&s| s) {
            any_scoped = true;
        }
        if let Some((_, ty)) = info.iter().find(|(s, _)| matches!(s, Shape::Bare)) {
            errors.push(syn::Error::new_spanned(
                ty,
                "derive(Recursive): a recursive field must sit behind a pointer \
                 or container implementing machines::cata::Holes",
            ));
            continue;
        }
        hole_count += info
            .iter()
            .filter(|(s, _)| matches!(s, Shape::Chain(_)))
            .count();
        // A field forced to be a hole is in an unknown container: borrowed face only.
        let forced = |i: usize| plain_forced.get(i).copied().unwrap_or(false);
        let wrappers = |s: &Shape| match s {
            Shape::Chain(c) => c.iter().map(|(w, _)| w.clone()).collect(),
            _ => Vec::new(),
        };
        let named = |w: &Type, names: &[&str]| {
            matches!(w, Type::Path(tp) if tp.path.segments.last()
                .is_some_and(|seg| names.iter().any(|n| seg.ident == n)))
        };
        let known = ["Box", "Vec", "Option", "Thunk"];
        if info
            .iter()
            .enumerate()
            .any(|(i, (s, _))| forced(i) || wrappers(s).iter().any(|w| !named(w, &known)))
        {
            movable = false;
        }
        if info
            .iter()
            .enumerate()
            .any(|(i, (s, _))| !forced(i) && wrappers(s).iter().any(|w| named(w, &["Thunk"])))
        {
            borrowable = false;
        }

        // layer variant: holes as Mapped projections, payloads borrowed
        // The field names, for a variant with named fields. A tuple variant has none.
        let names: Vec<syn::Ident> = fields_vec
            .iter()
            .enumerate()
            .map(|(i, f)| f.ident.clone().unwrap_or_else(|| format_ident!("f{}", i)))
            .collect();
        // The local names the generated code binds the fields to. They are by place, and
        // not by field name: a field named `alg`, `env` or `k` must not hide a name of the
        // driver.
        let binds: Vec<syn::Ident> = (0..fields_vec.len())
            .map(|i| format_ident!("__machines_f{}", i))
            .collect();
        // A variant's field types: `{ a: T }` or `( T )`. Each named field gets its doc.
        let decl_with = |ts: &[proc_macro2::TokenStream], docs: &[String]| {
            if braces {
                quote! { { #( #[doc = #docs] #names: #ts ),* } }
            } else {
                quote! { ( #(#ts),* ) }
            }
        };
        // A value of a variant, or a pattern for one: `{ a: e }` or `( e )`. The local
        // names differ from the field names, so clippy's `redundant_field_names` stays
        // quiet.
        let ctor_with = |es: &[proc_macro2::TokenStream]| {
            if braces {
                quote! { { #(#names: #es),* } }
            } else {
                quote! { ( #(#es),* ) }
            }
        };
        let binds_ts: Vec<_> = binds.iter().map(|b| quote!(#b)).collect();
        let pb = ctor_with(&binds_ts);
        let vname_s = vname.to_string();
        let layer_doc = format!("The layer of `{name}::{vname_s}`.");
        let owned_doc = format!("The owned layer of `{name}::{vname_s}`.");
        let field_docs = |owned: bool| -> Vec<String> {
            info.iter()
                .zip(&names)
                .map(|((s, _), n)| match (s, owned) {
                    (Shape::Chain(_), _) => format!("The folded value of the `{n}` field."),
                    (_, false) => format!("The `{n}` field, borrowed from the tree."),
                    (_, true) => format!("The `{n}` field, moved out of the tree."),
                })
                .collect()
        };

        let tys: Vec<_> = info
            .iter()
            .map(|(s, ty)| match s {
                Shape::Chain(c) => mapped_ty(c),
                _ => {
                    has_payload = true;
                    quote!(&'__machines_a #ty)
                }
            })
            .collect();
        let lv = decl_with(&tys, &field_docs(false));
        layer_variants.push(quote! { #[doc = #layer_doc] #vname #lv });
        // owned layer variant: same holes, payloads by value
        let otys: Vec<_> = info
            .iter()
            .map(|(s, ty)| match s {
                Shape::Chain(c) => mapped_ty(c),
                _ => quote!(#ty),
            })
            .collect();
        let ov = decl_with(&otys, &field_docs(true));
        owned_variants.push(quote! { #[doc = #owned_doc] #vname #ov });

        // unzip: holes via unzip_with chains; borrowed payloads copy free
        let dup_stmts = info.iter().enumerate().map(|(i, (s, _))| {
            let f = &binds[i];
            let (fa, fb) = (format_ident!("{}a", f), format_ident!("{}b", f));
            match s {
                Shape::Chain(c) => {
                    let e = unzip_expr(c, quote!(#f));
                    quote! { let (#fa, #fb) = #e; }
                }
                _ => quote! { let (#fa, #fb) = (#f, #f); },
            }
        });
        let las: Vec<_> = binds.iter().map(|f| format_ident!("{}a", f)).collect();
        let lbs: Vec<_> = binds.iter().map(|f| format_ident!("{}b", f)).collect();
        let las_ts: Vec<_> = las.iter().map(|x| quote!(#x)).collect();
        let lbs_ts: Vec<_> = lbs.iter().map(|x| quote!(#x)).collect();
        let (ca, cb) = (ctor_with(&las_ts), ctor_with(&lbs_ts));
        unzip_arms.push(quote! {
            #layer::#vname #pb => {
                #(#dup_stmts)*
                (#layer::#vname #ca, #layer::#vname #cb)
            }
        });

        // fold: borrowed match; holes via map_ref chains; payloads pass as refs
        let steps = info.iter().enumerate().map(|(i, (s, _))| {
            let f = &binds[i];
            match s {
                Shape::Chain(c) => {
                    let e = map_expr(c, quote!(#f));
                    quote! {
                        let #f = match #e {
                            ::core::ops::ControlFlow::Continue(__m) => __m,
                            ::core::ops::ControlFlow::Break(__x) => {
                                return ::core::ops::ControlFlow::Break(__x)
                            }
                        };
                    }
                }
                _ => quote! {},
            }
        });
        fold_arms.push(quote! {
            #name::#vname #pb => {
                #(#steps)*
                ::core::ops::ControlFlow::Continue(alg.reduce(env, #layer::#vname #pb))
            }
        });
        // scoped arms: env is &mut; #[recursive(scope)] holes bracketed by
        // a Drop guard (restore on normal exit, Break, and panic alike)
        let ssteps = info.iter().enumerate().map(|(i, (s, _))| {
            let f = &binds[i];
            match s {
                Shape::Chain(c) => {
                    let e = try_map_scoped(c, quote!(#f));
                    if scoped_fields.get(i).copied().unwrap_or(false) {
                        quote! {
                            let #f = {
                                let mut __g = #AC::cata::ScopeGuard::new(&mut *env);
                                let env = __g.env();
                                match #e {
                                    ::core::ops::ControlFlow::Continue(__m) => __m,
                                    ::core::ops::ControlFlow::Break(__x) => {
                                        return ::core::ops::ControlFlow::Break(__x)
                                    }
                                }
                            };
                        }
                    } else {
                        quote! {
                            let #f = match #e {
                                ::core::ops::ControlFlow::Continue(__m) => __m,
                                ::core::ops::ControlFlow::Break(__x) => {
                                    return ::core::ops::ControlFlow::Break(__x)
                                }
                            };
                        }
                    }
                }
                _ => quote! {},
            }
        });
        scoped_arms.push(quote! {
            #name::#vname #pb => {
                #(#ssteps)*
                ::core::ops::ControlFlow::Continue(alg.reduce(&*env, #layer::#vname #pb))
            }
        });
        // consuming arms: holes via try_map_move chains, payloads moved,
        // absorption bubbles (remaining thunks drop unforced)
        let msteps = info.iter().enumerate().map(|(i, (s, _))| {
            let f = &binds[i];
            match s {
                Shape::Chain(c) => {
                    let e = try_move_expr(c, quote!(#f));
                    quote! {
                        let #f = match #e {
                            ::core::ops::ControlFlow::Continue(__m) => __m,
                            ::core::ops::ControlFlow::Break(__x) => {
                                return ::core::ops::ControlFlow::Break(__x)
                            }
                        };
                    }
                }
                _ => quote! {},
            }
        });
        into_arms.push(quote! {
            #name::#vname #pb => {
                #(#msteps)*
                ::core::ops::ControlFlow::Continue(alg.reduce(env, #owned::#vname #pb))
            }
        });
        let cons: Vec<_> = info
            .iter()
            .enumerate()
            .map(|(i, (s, _))| {
                let f = &binds[i];
                match s {
                    Shape::Chain(c) => wrap_expr(c, quote!(#f)),
                    _ => quote!(#f),
                }
            })
            .collect();
        let cc = ctor_with(&cons);
        embed_arms.push(quote! {
            #owned::#vname #pb => #name::#vname #cc
        });
        // split_with arm: unzip children pairs (free), lend payload refs to
        // k with the B-children, then rebuild the owned A-layer by move.
        let split_stmts = info.iter().enumerate().map(|(i, (s, _))| {
            let f = &binds[i];
            let (fa, fb) = (format_ident!("{}a", f), format_ident!("{}b", f));
            match s {
                Shape::Chain(c) => {
                    let e = unzip_expr(c, quote!(#f));
                    quote! { let (#fa, #fb) = #e; }
                }
                _ => quote! {},
            }
        });
        let borrowed_view: Vec<_> = info
            .iter()
            .enumerate()
            .map(|(i, (s, _))| {
                let f = &binds[i];
                let fb = format_ident!("{}b", f);
                match s {
                    Shape::Chain(_) => quote!(#fb),
                    _ => quote!(&#f),
                }
            })
            .collect();
        let owned_rebuild: Vec<_> = info
            .iter()
            .enumerate()
            .map(|(i, (s, _))| {
                let f = &binds[i];
                let fa = format_ident!("{}a", f);
                match s {
                    Shape::Chain(_) => quote!(#fa),
                    _ => quote!(#f),
                }
            })
            .collect();
        let (bv, orb) = (ctor_with(&borrowed_view), ctor_with(&owned_rebuild));
        split_arms.push(quote! {
            #owned::#vname #pb => {
                #(#split_stmts)*
                let __o = k(#layer::#vname #bv);
                (#owned::#vname #orb, __o)
            }
        });
    }

    if let Some(e) = joined(errors) {
        return e.to_compile_error();
    }
    if hole_count == 0 {
        let n = &ast.ident;
        return syn::Error::new_spanned(
            n,
            format!(
                "derive(Recursive): no recursive positions found \
                 (expected a field like Box<{n}>, Vec<{n}>, or W<{n}> with W: Holes; \
                 write the type's own name, as `Self` is not read as a child)"
            ),
        )
        .to_compile_error();
    }

    let layer_decl_toks = layer_decl(has_payload);
    // borrowed layers hold `&'a P`: every enum type param must outlive 'a
    let layer_where = {
        // Each predicate with its own comma: the user's clause may end in a comma.
        let user = ast.generics.where_clause.as_ref().map(|w| {
            let p = w.predicates.iter();
            quote!(#(#p,)*)
        });
        if has_payload && !ep.is_empty() {
            quote!(where #user #(#ep: '__machines_a,)*)
        } else if user.is_some() {
            quote!(where #user)
        } else {
            quote!()
        }
    };
    let (_layer_generics, layer_args, layer_ab, layer_a, layer_b, layer_bx) = if has_payload {
        (
            quote!(<'__machines_a, #(#ep,)* __MachinesT>),
            quote!(<'__machines_a, #(#ep,)* __MachinesT>),
            quote!(<'__machines_a, #(#ep,)* (__MachinesA, __MachinesB)>),
            quote!(<'__machines_a, #(#ep,)* __MachinesA>),
            quote!(<'__machines_a, #(#ep,)* __MachinesB>),
            quote!(<'__machines_x, #(#ep,)* __MachinesB>),
        )
    } else {
        (
            quote!(<#(#ep,)* __MachinesT>),
            quote!(<#(#ep,)* __MachinesT>),
            quote!(<#(#ep,)* (__MachinesA, __MachinesB)>),
            quote!(<#(#ep,)* __MachinesA>),
            quote!(<#(#ep,)* __MachinesB>),
            quote!(<#(#ep,)* __MachinesB>),
        )
    };
    // positivity lint: stable proc macros cannot emit warnings; a call to
    // a deprecated shim is the one channel that reaches the user
    let positivity = if positivity_suspects.is_empty() {
        quote! {}
    } else {
        // user-code spans dodge external-macro lint suppression AND point
        // the warning at the suspect field itself
        let triggers = positivity_suspects.iter().map(|sp| {
            quote::quote_spanned! {*sp=>
                __machines_positivity_suspect();
            }
        });
        quote! {
            #[deprecated(note = "machines: this payload names `dyn ... Self ...`, which may be \
                a non-positive occurrence. A fold over a value built from it may not end \
                (the derive has no positivity checker; see \
                https://github.com/Lambda-Logan/machines/blob/main/examples/walls.rs). If the \
                field is data, mark it #[recursive(payload)] to silence this warning.")]
            #[allow(dead_code)]
            fn __machines_positivity_suspect() {}
            #[allow(dead_code)]
            fn __machines_positivity_trigger() {
                #(#triggers)*
            }
        }
    };

    let borrowed_fold = if any_scoped {
        quote! {
            /// Fold in a scoped environment (generated). Here `env` is `&mut`, and the
            /// driver brackets each `#[recursive(scope)]` hole with a `ScopeGuard`.
            /// Plainly, the guard restores the environment on a normal exit, on an
            /// absorption `Break` and on a panic alike. The model
            /// [`agda/AbsorbEnv.agda`](https://github.com/Lambda-Logan/machines/blob/main/agda/AbsorbEnv.agda)
            /// (`AbsorbEnv.naive-leaks`, `AbsorbEnv.balG`, `AbsorbEnv.agree`) covers the
            /// normal exit and the `Break` only. A Rust test, not the model, checks the
            /// panic path.
            /// Field order is scoping order, so the order is contract. An algebra still
            /// reads `&Env`, and only the driver moves it.
            #vis fn fold_in<__MachinesEnv, __MachinesAlg>(&self, env: &mut __MachinesEnv, alg: &__MachinesAlg) -> __MachinesAlg::Out
            where
                __MachinesEnv: #AC::cata::ScopedEnv + ?::core::marker::Sized,
                __MachinesAlg: #AC::cata::FoldAlg<#name #ty_g, __MachinesEnv> + ?::core::marker::Sized,
            {
                fn self_fold #impl_g_env_scoped (
                    alg: &__MachinesAlg,
                    env: &mut __MachinesEnv,
                    e: &#name #ty_g,
                ) -> ::core::ops::ControlFlow<__MachinesAlg::Out, __MachinesAlg::Out>
                where
                    __MachinesEnv: #AC::cata::ScopedEnv + ?::core::marker::Sized,
                    __MachinesAlg: #AC::cata::FoldAlg<#name #ty_g, __MachinesEnv> + ?::core::marker::Sized,
                    #inner_where
                {
                    match e { #(#scoped_arms),* }
                }
                match self_fold(alg, env, self) {
                    ::core::ops::ControlFlow::Continue(x) => x,
                    ::core::ops::ControlFlow::Break(x) => x,
                }
            }
        }
    } else if borrowable {
        quote! {
            /// Fold with a bottom-up algebra, borrowing the tree (generated). The derive
            /// adds no bounds: it lends each payload to the algebra, and clones none of
            /// them. The derive leaves this driver out for a tree whose holes are
            /// `Thunk`s, because codata has a consuming face alone.
            #vis fn fold<__MachinesEnv: ?::core::marker::Sized, __MachinesAlg>(&self, env: &__MachinesEnv, alg: &__MachinesAlg) -> __MachinesAlg::Out
            where
                __MachinesAlg: #AC::cata::FoldAlg<#name #ty_g, __MachinesEnv> + ?::core::marker::Sized,
            {
                fn self_fold #impl_g_env (
                    alg: &__MachinesAlg,
                    env: &__MachinesEnv,
                    e: &#name #ty_g,
                ) -> ::core::ops::ControlFlow<__MachinesAlg::Out, __MachinesAlg::Out>
                where
                    __MachinesEnv: ?::core::marker::Sized,
                    __MachinesAlg: #AC::cata::FoldAlg<#name #ty_g, __MachinesEnv> + ?::core::marker::Sized,
                    #inner_where
                {
                    match e { #(#fold_arms),* }
                }
                match self_fold(alg, env, self) {
                    ::core::ops::ControlFlow::Continue(x) => x,
                    ::core::ops::ControlFlow::Break(x) => x,
                }
            }
        }
    } else {
        quote! {}
    };

    let consuming = if movable {
        quote! {
            /// The owned pattern functor (generated). It carries payloads by value, for a
            /// consuming fold. This is the transformation family.
            #vis enum #owned<#(#epb,)* __MachinesT> #where_c { #(#owned_variants),* }

            impl #impl_g #AC::cata::RecursiveOwned for #name #ty_g #owned_where {
                type LayerOwned<__MachinesT> = #owned<#(#ep,)* __MachinesT>;
                fn embed(layer: #owned<#(#ep,)* #name #ty_g>) -> #name #ty_g {
                    match layer { #(#embed_arms),* }
                }
                fn split_with<__MachinesA, __MachinesB, __MachinesO>(
                    layer: #owned<#(#ep,)* (__MachinesA, __MachinesB)>,
                    k: &dyn for<'__machines_x> ::core::ops::Fn(#layer #layer_bx) -> __MachinesO,
                ) -> (#owned<#(#ep,)* __MachinesA>, __MachinesO)
                where
                    Self: ::core::marker::Sized + 'static,
                    __MachinesB: 'static,
                {
                    match layer { #(#split_arms),* }
                }
            }

            impl #impl_g #name #ty_g #owned_where {
                /// Fold the tree, consuming it (generated). The driver moves each payload
                /// into an owned layer, and it clones nothing. A rewrite (`Out = Self`)
                /// reuses a payload as it stands. The driver forces a `Thunk` by value,
                /// so a single forcing is static on this path.
                ///
                /// # Limits
                /// The derive emits this driver only when every hole container is
                /// movable: a `Box`, a `Vec`, an `Option` or a `Thunk`. A shared or
                /// memoised structure cannot be consumed.
                ///
                /// The tree type must not implement `Drop`. A consuming fold
                /// destructures the tree, and a `Drop` type forbids that. The compiler
                /// reports `E0509` at the derive. Move the instrumentation into a payload
                /// token instead, as
                /// [`examples/hylo.rs`](https://github.com/Lambda-Logan/machines/blob/main/examples/hylo.rs) does.
                #vis fn into_fold<__MachinesEnv: ?::core::marker::Sized, __MachinesAlg>(self, env: &__MachinesEnv, alg: &__MachinesAlg) -> __MachinesAlg::Out
                where
                    __MachinesAlg: #AC::cata::IntoFoldAlg<#name #ty_g, __MachinesEnv> + ?::core::marker::Sized,
                {
                    fn self_fold #impl_g_env (
                        alg: &__MachinesAlg,
                        env: &__MachinesEnv,
                        e: #name #ty_g,
                    ) -> ::core::ops::ControlFlow<__MachinesAlg::Out, __MachinesAlg::Out>
                    where
                        __MachinesEnv: ?::core::marker::Sized,
                        __MachinesAlg: #AC::cata::IntoFoldAlg<#name #ty_g, __MachinesEnv> + ?::core::marker::Sized,
                        #inner_where_owned
                    {
                        match e { #(#into_arms),* }
                    }
                    match self_fold(alg, env, self) {
                        ::core::ops::ControlFlow::Continue(x) => x,
                        ::core::ops::ControlFlow::Break(x) => x,
                    }
                }
            }
        }
    } else {
        quote! {}
    };

    quote! {
        #consuming

        /// The pattern functor of the derived type (generated). It borrows each payload
        /// from the tree, and its recursive positions carry the children's answers.
        #vis enum #layer #layer_decl_toks #layer_where { #(#layer_variants),* }

        #positivity

        impl #impl_g #AC::cata::Recursive for #name #ty_g #where_c {
            type Layer<'__machines_a, __MachinesT> = #layer #layer_args #gat_where;
            fn unzip<'__machines_a, __MachinesA, __MachinesB>(
                l: #layer #layer_ab,
            ) -> (#layer #layer_a, #layer #layer_b)
            where
                Self: '__machines_a,
            {
                match l { #(#unzip_arms),* }
            }
        }

        impl #impl_g #name #ty_g #where_c {
            #borrowed_fold

        }
    }
}

// ===================== mutual recursion =====================

use syn::ItemMod;

/// Which sort a hole chain bottoms out in.
#[derive(Clone, Copy, PartialEq)]
enum Sort {
    S1,
    S2,
}

enum Shape2 {
    Chain(Vec<(Type, Type)>, Sort),
    Payload,
}

fn classify2(ty: &Type, e1: &syn::Ident, e2: &syn::Ident) -> Shape2 {
    if let Type::Path(tp) = ty {
        if let Some(seg) = tp.path.segments.last() {
            if tp.path.segments.len() == 1 && seg.arguments.is_none() {
                if &seg.ident == e1 {
                    return Shape2::Chain(Vec::new(), Sort::S1);
                }
                if &seg.ident == e2 {
                    return Shape2::Chain(Vec::new(), Sort::S2);
                }
                return Shape2::Payload;
            }
            if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                let tys: Vec<&Type> = ab
                    .args
                    .iter()
                    .filter_map(|a| {
                        if let syn::GenericArgument::Type(t) = a {
                            Some(t)
                        } else {
                            None
                        }
                    })
                    .collect();
                if tys.len() == 1 {
                    if let Shape2::Chain(mut c, s) = classify2(tys[0], e1, e2) {
                        c.insert(0, (ty.clone(), tys[0].clone()));
                        return Shape2::Chain(c, s);
                    }
                }
            }
        }
    }
    Shape2::Payload
}

fn mapped_ty2(chain: &[(Type, Type)], leaf: &proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    match chain {
        [] => leaf.clone(),
        [(w, e), rest @ ..] => {
            let inner = mapped_ty2(rest, leaf);
            quote!(<#w as #AC::cata::Hole<#e>>::Mapped<#inner>)
        }
    }
}

fn try_map_expr2(
    chain: &[(Type, Type)],
    recv: proc_macro2::TokenStream,
    innermost: proc_macro2::TokenStream,
    absk: &syn::Ident,
    brkv: proc_macro2::TokenStream,
    scoped_env: bool,
) -> proc_macro2::TokenStream {
    match chain {
        [] => quote! {
            match #innermost(alg, env, #recv) {
                ::core::ops::ControlFlow::Break(__b) => ::core::ops::ControlFlow::Break(__b),
                ::core::ops::ControlFlow::Continue(__v) => {
                    if alg.#absk(&__v) {
                        ::core::ops::ControlFlow::Break(#brkv(__v))
                    } else {
                        ::core::ops::ControlFlow::Continue(__v)
                    }
                }
            }
        },
        [(w, e), rest @ ..] => {
            let inner = try_map_expr2(rest, quote!(__c), innermost, absk, brkv, scoped_env);
            if scoped_env {
                quote!(<#w as #AC::cata::Holes<#e>>::map_ref_until_with(#recv, &mut *env, &|env, __c| #inner))
            } else {
                quote!(<#w as #AC::cata::Holes<#e>>::map_ref_until(#recv, &|__c| #inner))
            }
        }
    }
}

fn map_expr2(
    chain: &[(Type, Type)],
    recv: proc_macro2::TokenStream,
    innermost: proc_macro2::TokenStream,
    scoped_env: bool,
) -> proc_macro2::TokenStream {
    match chain {
        [] => quote!(#innermost(alg, env, #recv)),
        [(w, e), rest @ ..] => {
            let inner = map_expr2(rest, quote!(__c), innermost, scoped_env);
            if scoped_env {
                quote!(<#w as #AC::cata::Holes<#e>>::map_ref_with(#recv, &mut *env, &|env, __c| #inner))
            } else {
                quote!(<#w as #AC::cata::Holes<#e>>::map_ref(#recv, &|__c| #inner))
            }
        }
    }
}

/// Whether any field of the family carries `#[recursive(scope)]` or
/// `#[recursive(scope_prev)]`. The environment is then `&mut`, and the driver hands it to a
/// closure over the holes as that closure's state.
fn family_is_scoped(enums: &[&mut syn::ItemEnum]) -> bool {
    enums
        .iter()
        .flat_map(|e| &e.variants)
        .flat_map(|v| &v.fields)
        .any(|f| read_marks(&f.attrs, Site::Family).is_ok_and(|m| m.scope != Guard::Plain))
}

/// Mutual recursion for a two-sort family. Apply to a module holding
/// exactly two enums:
///
/// ```ignore
/// #[recursive_family]
/// mod ir {
///     pub enum Val { Lit(i64), Exists(#[recursive(scope)] Box<Rel>) }
///     pub enum Rel { Table(String), Filter(Box<Rel>, Box<Val>) }
/// }
/// ```
///
/// The macro generates four things. The first is one two-hole layer per sort,
/// `{E}Layer<'a, S1, S2>`. The second is an algebra trait for this family alone,
/// `{E1}{E2}Fold<Env>`, which carries `Out1`, `Out2` and one reduce per sort. The third is
/// a pair of mutual drivers. The fourth is the absorbing face: a bubble enum
/// `{E1}{E2}Brk`, an absorb trait `{E1}{E2}Absorb<Env>`, and one entry per sort.
///
/// The drivers come in two shapes. Say that some field carries `#[recursive(scope)]` or
/// `#[recursive(scope_prev)]`. The drivers are then `fold_in2` and `try_fold_in2` over a
/// `machines::cata::ScopedEnv`, and the macro brackets each marked hole with a `Drop`
/// guard. Plainly, the guard restores the environment on a normal exit, on a bubble and on
/// a panic alike. The model `agda/AbsorbEnv.agda` (`AbsorbEnv.naive-leaks`,
/// `AbsorbEnv.balG`, `AbsorbEnv.agree`) covers the normal exit and the bubble only. A Rust
/// test in `tests/witnesses.rs`, not the model, checks the panic path. Otherwise the
/// drivers are `fold2` and `try_fold2`
/// over `&Env`.
///
/// Four attributes mark a field of a family:
///
/// * `#[recursive(hole)]` marks an opaque field type as a hole of its own sort.
/// * `#[recursive(payload)]` marks a field as a payload.
/// * `#[recursive(scope)]` marks a hole that the driver brackets with a scope guard.
/// * `#[recursive(scope_prev)]` does the same, and it feeds the frame the folded value of
///   the preceding field, through `machines::cata::ScopedEnvWith`. The preceding field
///   must be a hole.
///
/// The marks have the grammar of `#[derive(Recursive)]`, without `hole = ".."`. As that
/// derive does, the macro rejects a field that names a sort where it sees no hole.
///
/// A generated name drops the `r#` prefix of a raw name: `r#type` gives `typeLayer` and
/// `reduce_type`. The macro rejects a family whose generated names clash with each other or
/// with an item of the module.
///
/// # Limits
/// A family holds exactly two sorts. The macro rejects a module with any other number of
/// enums.
///
/// A `#[cfg]` on a variant goes on each generated counterpart of the variant. The macro
/// rejects a `#[cfg]` on a field or on a sort. It also rejects a conditional variant that
/// alone gives its layer a parameter, because the layer's parameters cannot change with a
/// cfg. The macro runs before rustc expands a `cfg_attr`, so it rejects a `cfg_attr` that
/// holds a `cfg` or a mark.
///
/// A variant is a tuple variant or a unit variant. The macro rejects a variant with named
/// fields.
///
/// The macro rejects an enum with a type, lifetime or const parameter.
///
/// The drivers borrow the tree. No consuming mutual driver exists, so a two-sort family has
/// no counterpart to `into_fold`.
#[proc_macro_attribute]
pub fn recursive_family(
    _attr: proc_macro::TokenStream,
    item: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let m = parse_macro_input!(item as ItemMod);
    expand_family(m).into()
}

/// The name of an item in the type namespace of a module, if the item has one.
fn type_name(item: &syn::Item) -> Option<&syn::Ident> {
    match item {
        syn::Item::Enum(i) => Some(&i.ident),
        syn::Item::Struct(i) => Some(&i.ident),
        syn::Item::Union(i) => Some(&i.ident),
        syn::Item::Trait(i) => Some(&i.ident),
        syn::Item::TraitAlias(i) => Some(&i.ident),
        syn::Item::Type(i) => Some(&i.ident),
        syn::Item::Mod(i) => Some(&i.ident),
        _ => None,
    }
}

/// Rejects a `cfg_attr` that the family macro cannot read. The macro runs before rustc
/// expands a `cfg_attr`, so a `cfg` or a `#[recursive]` mark inside one is not seen.
fn hidden_in_cfg_attr(attrs: &[syn::Attribute], errors: &mut Vec<syn::Error>) {
    let (cfg, recursive) = (format_ident!("cfg"), format_ident!("recursive"));
    errors.extend(
        attrs
            .iter()
            .filter(|a| a.path().is_ident("cfg_attr"))
            .filter(|a| {
                let ts = quote!(#a);
                mentions(&ts, &cfg) || mentions(&ts, &recursive)
            })
            .map(|a| {
                syn::Error::new_spanned(
                    a,
                    "#[recursive_family] reads `cfg` and `#[recursive]` before rustc expands \
                     `cfg_attr`, so it cannot see one inside a `cfg_attr`. Write it as an \
                     attribute of its own",
                )
            }),
    );
}

fn expand_family(mut m: ItemMod) -> proc_macro2::TokenStream {
    let Some((_, items)) = m.content.as_mut() else {
        return syn::Error::new_spanned(&m, "recursive_family needs an inline module")
            .to_compile_error();
    };
    // The names in the type namespace of the module, other than the two sorts. A generated
    // name must not take one of them.
    let taken: Vec<syn::Ident> = items
        .iter()
        .filter(|i| !matches!(i, syn::Item::Enum(_)))
        .filter_map(type_name)
        .cloned()
        .collect();
    let mut enums: Vec<&mut syn::ItemEnum> = items
        .iter_mut()
        .filter_map(|i| {
            if let syn::Item::Enum(e) = i {
                Some(e)
            } else {
                None
            }
        })
        .collect();
    if enums.len() != 2 {
        return syn::Error::new_spanned(&m.ident, "recursive_family: exactly two enums (v1)")
            .to_compile_error();
    }
    if let Some(e) = enums.iter().find(|e| !e.generics.params.is_empty()) {
        return syn::Error::new_spanned(
            &e.generics,
            "recursive_family does not support generic parameters (v1): write the two enums \
             without type, lifetime or const parameters",
        )
        .to_compile_error();
    }
    // Every bad mark and every refused field, so that the compiler reports each of them.
    let mut errors: Vec<syn::Error> = Vec::new();
    // allow(loop): each sort's own attributes are checked once.
    for e in &enums {
        stray_marks(&e.attrs, &mut errors);
        hidden_in_cfg_attr(&e.attrs, &mut errors);
        errors.extend(
            e.attrs
                .iter()
                .filter(|a| a.path().is_ident("cfg"))
                .map(|a| {
                    syn::Error::new_spanned(
                        a,
                        "a sort of a family takes no `#[cfg]`: the generated items name both \
                         sorts. Put the `#[cfg]` on the module",
                    )
                }),
        );
    }
    let (n1, n2) = (enums[0].ident.clone(), enums[1].ident.clone());
    let (l1, l2) = (format_ident!("{}Layer", n1), format_ident!("{}Layer", n2));
    let alg_trait = format_ident!("{}{}Fold", n1, n2);
    let absorb_trait = format_ident!("{}{}Absorb", n1, n2);
    let brk = format_ident!("{}{}Brk", n1, n2);
    // A raw name such as `r#type` gives `reduce_type`: the prefix is not part of the name.
    let (r1, r2) = (
        format_ident!("reduce_{}", n1.unraw().to_string().to_lowercase()),
        format_ident!("reduce_{}", n2.unraw().to_string().to_lowercase()),
    );
    // Two generated names that are the same, or a generated name that is already taken,
    // give an error here. The compiler's own error points at the macro, not at the cause.
    if r1 == r2 {
        errors.push(syn::Error::new_spanned(
            &n2,
            format!(
                "the two sorts `{n1}` and `{n2}` give one method name, `{r1}`, to the \
                 algebra trait. Rename one of the sorts"
            ),
        ));
    }
    let generated = [&l1, &l2, &alg_trait, &absorb_trait, &brk];
    let sorts = [&n1, &n2];
    errors.extend(generated.iter().filter_map(|g| {
        let g_s = g.unraw().to_string();
        let clash = sorts
            .iter()
            .copied()
            .chain(&taken)
            .find(|t| t.unraw() == g_s)?;
        Some(syn::Error::new_spanned(
            clash,
            format!(
                "#[recursive_family] generates an item named `{g_s}` in this module, and \
                 this name is already taken. Rename this item"
            ),
        ))
    }));
    let vis = enums[0].vis.clone();

    let mut any_scoped = false;
    let scoped_env = family_is_scoped(&enums);
    // ScopedEnvWith<I> bounds required by scope_prev sites (I = the
    // preceding hole's folded type, in algebra-generic form)
    let mut scope_info_bounds: Vec<proc_macro2::TokenStream> = Vec::new();
    let mut has_payload = [false, false];
    // uses[idx][s]: enum idx's layer mentions sort-s holes — hole-less
    // sorts must not emit phantom params (E0392, the family edition)
    let mut uses = [[false, false], [false, false]];
    let mut layer_variants = [Vec::new(), Vec::new()];
    let mut arms = [Vec::new(), Vec::new()];
    let mut try_arms: [Vec<proc_macro2::TokenStream>; 2] = [Vec::new(), Vec::new()];
    // The variants that carry a `#[cfg]`, with what each one gives its layer: a payload, and
    // a hole of each sort. A layer's parameters must not change with a cfg.
    let mut conditional: Vec<(syn::Ident, usize, bool, [bool; 2])> = Vec::new();

    // allow(loop): one pass over the family's enums fills the lists of generated code together.
    for (idx, en) in enums.iter_mut().enumerate() {
        let name = en.ident.clone();
        let layer = if idx == 0 { &l1 } else { &l2 };
        let self_fold = [
            format_ident!("__machines_self_fold1"),
            format_ident!("__machines_self_fold2"),
        ];
        // allow(loop): one pass over the variants fills the lists of generated code together.
        for v in &mut en.variants {
            let vname = &v.ident;
            stray_marks(&v.attrs, &mut errors);
            hidden_in_cfg_attr(&v.attrs, &mut errors);
            // A variant's `#[cfg]` goes on each generated counterpart: the layer variant and
            // the match arms. The macro runs before rustc evaluates the cfg.
            let cfgs: Vec<syn::Attribute> = v
                .attrs
                .iter()
                .filter(|a| a.path().is_ident("cfg"))
                .cloned()
                .collect();
            let fields = match &mut v.fields {
                Fields::Unit => {
                    let doc = format!("The layer of `{name}::{vname}`.");
                    layer_variants[idx].push(quote! { #(#cfgs)* #[doc = #doc] #vname });
                    let red = if idx == 0 { &r1 } else { &r2 };
                    arms[idx].push(quote! {
                        #(#cfgs)* #name::#vname => alg.#red(&*env, #layer::#vname)
                    });
                    let absk = if idx == 0 {
                        format_ident!("absorbing1")
                    } else {
                        format_ident!("absorbing2")
                    };
                    let bv = if idx == 0 {
                        quote!(#brk::S1)
                    } else {
                        quote!(#brk::S2)
                    };
                    try_arms[idx].push(quote! {
                        #(#cfgs)* #name::#vname => {
                            let __v = alg.#red(&*env, #layer::#vname);
                            if alg.#absk(&__v) {
                                ::core::ops::ControlFlow::Break(#bv(__v))
                            } else {
                                ::core::ops::ControlFlow::Continue(__v)
                            }
                        }
                    });
                    continue;
                }
                Fields::Unnamed(f) => f,
                Fields::Named(_) => {
                    errors.push(syn::Error::new_spanned(
                        vname,
                        "named fields unsupported (v1)",
                    ));
                    continue;
                }
            };
            let mut shapes = Vec::new();
            let mut scoped = Vec::new();
            // What this variant gives its layer: a payload, and a hole of each sort.
            let (mut v_payload, mut v_uses) = (false, [false, false]);
            // allow(loop): reads each field's attributes and records its shape and scope.
            for f in &mut fields.unnamed {
                let marks = read_marks(&f.attrs, Site::Family).unwrap_or_else(|e| {
                    errors.push(e);
                    Marks::default()
                });
                hidden_in_cfg_attr(&f.attrs, &mut errors);
                errors.extend(
                    f.attrs
                        .iter()
                        .filter(|a| a.path().is_ident("cfg"))
                        .map(|a| {
                            syn::Error::new_spanned(
                                a,
                                "a field of a family takes no `#[cfg]`: the generated code \
                                 names each field by its place, and a cfg moves the places \
                                 of the fields after it. Put the `#[cfg]` on the variant, and \
                                 write one variant for each case",
                            )
                        }),
                );
                // attribute macros must strip helper attrs from the output
                f.attrs.retain(|a| !a.path().is_ident("recursive"));
                if marks.scope != Guard::Plain {
                    any_scoped = true;
                }
                let shape = match marks.kind {
                    Some(Kind::Payload) => Shape2::Payload,
                    Some(Kind::Hole) => {
                        // literal field type, sort = whichever ident it names;
                        // default to self-sort when opaque. A depth-1 chain.
                        let s = match classify2(&f.ty, &n1, &n2) {
                            Shape2::Chain(_, s) => s,
                            Shape2::Payload if idx == 0 => Sort::S1,
                            Shape2::Payload => Sort::S2,
                        };
                        let elem: Type = if s == Sort::S1 {
                            syn::parse_quote!(#n1)
                        } else {
                            syn::parse_quote!(#n2)
                        };
                        Shape2::Chain(vec![(f.ty.clone(), elem)], s)
                    }
                    // `hole = "Type"` is an error at this site, so it does not arrive here.
                    _ => classify2(&f.ty, &n1, &n2),
                };
                // A field that names a sort where no hole is seen is skipped by every fold:
                // refused, not skipped. A `#[recursive(payload)]` mark is the user's word
                // that it is data.
                if marks.kind.is_none() && matches!(shape, Shape2::Payload) {
                    let ty = &f.ty;
                    let ts = quote!(#ty);
                    if let Some(sort) = [&n1, &n2].into_iter().find(|n| mentions(&ts, n)) {
                        errors.push(unseen_children(&f.ty, sort));
                    }
                }
                match &shape {
                    Shape2::Chain(_, s) => v_uses[if *s == Sort::S1 { 0 } else { 1 }] = true,
                    Shape2::Payload => {
                        v_payload = true;
                        if marks.scope != Guard::Plain {
                            errors.push(scope_on_payload(&f.ty));
                        }
                    }
                }
                // `scope_prev` feeds the frame the folded value of the preceding field.
                if marks.scope == Guard::ScopePrev {
                    match shapes.last() {
                        None => errors.push(syn::Error::new_spanned(
                            &f.ty,
                            "scope_prev needs a preceding field to draw from",
                        )),
                        Some((Shape2::Payload, _)) => errors.push(syn::Error::new_spanned(
                            &f.ty,
                            "scope_prev: the preceding field must be a hole \
                             (its folded value feeds the frame)",
                        )),
                        Some(_) => {}
                    }
                }
                shapes.push((shape, f.ty.clone()));
                scoped.push(marks.scope);
            }
            if cfgs.is_empty() {
                has_payload[idx] |= v_payload;
                uses[idx][0] |= v_uses[0];
                uses[idx][1] |= v_uses[1];
            } else {
                conditional.push((vname.clone(), idx, v_payload, v_uses));
            }
            let binds: Vec<_> = (0..shapes.len()).map(|i| format_ident!("f{}", i)).collect();
            let tys: Vec<_> = shapes
                .iter()
                .map(|(s, ty)| match s {
                    Shape2::Chain(c, sort) => {
                        let leaf = if *sort == Sort::S1 {
                            quote!(__MachinesS1)
                        } else {
                            quote!(__MachinesS2)
                        };
                        mapped_ty2(c, &leaf)
                    }
                    Shape2::Payload => quote!(&'__machines_a #ty),
                })
                .collect();
            let doc = format!("The layer of `{name}::{vname}`.");
            layer_variants[idx].push(quote! { #(#cfgs)* #[doc = #doc] #vname( #(#tys),* ) });
            let steps: Vec<_> = shapes
                .iter()
                .enumerate()
                .map(|(i, (s, _))| {
                    let f = &binds[i];
                    match s {
                        Shape2::Chain(c, sort) => {
                            let inner = if *sort == Sort::S1 {
                                let sf = &self_fold[0];
                                quote!(#sf)
                            } else {
                                let sf = &self_fold[1];
                                quote!(#sf)
                            };
                            let e = map_expr2(c, quote!(#f), inner, scoped_env);
                            match scoped[i] {
                                Guard::Scope => quote! {
                                    let #f = {
                                        let mut __g = #AC::cata::ScopeGuard::new(&mut *env);
                                        let env = __g.env();
                                        #e
                                    };
                                },
                                Guard::ScopePrev => {
                                    // The field loop checks the preceding field. A bad one
                                    // is an error, and the error stops the expansion.
                                    let Some((Shape2::Chain(pc, ps), _)) =
                                        i.checked_sub(1).map(|p| &shapes[p])
                                    else {
                                        return quote! {};
                                    };
                                    let leaf = if *ps == Sort::S1 {
                                        quote!(__MachinesAlg::Out1)
                                    } else {
                                        quote!(__MachinesAlg::Out2)
                                    };
                                    scope_info_bounds.push(mapped_ty2(pc, &leaf));
                                    let prev = &binds[i - 1];
                                    quote! {
                                        let #f = {
                                            let __fr = #AC::cata::ScopedEnvWith::enter_with(
                                                &mut *env, &#prev,
                                            );
                                            let mut __g =
                                                #AC::cata::ScopeGuard::from_frame(&mut *env, __fr);
                                            let env = __g.env();
                                            #e
                                        };
                                    }
                                }
                                Guard::Plain => quote! { let #f = #e; },
                            }
                        }
                        Shape2::Payload => quote! {},
                    }
                })
                .collect();
            let red = if idx == 0 { &r1 } else { &r2 };
            arms[idx].push(quote! {
                #(#cfgs)* #name::#vname( #(#binds),* ) => {
                    #(#steps)*
                    alg.#red(&*env, #layer::#vname(#(#binds),*))
                }
            });

            // absorbing (try) arms: same guards, break-typed traversal,
            // per-sort absorption checks, either-shaped bubble
            let absk = if idx == 0 {
                format_ident!("absorbing1")
            } else {
                format_ident!("absorbing2")
            };
            let bv = if idx == 0 {
                quote!(#brk::S1)
            } else {
                quote!(#brk::S2)
            };
            let try_steps: Vec<_> = shapes
                .iter()
                .enumerate()
                .map(|(i, (s, _))| {
                    let f = &binds[i];
                    match s {
                        Shape2::Chain(c, sort) => {
                            let (inner, iabsk, ibv) = if *sort == Sort::S1 {
                                let sf = format_ident!("__machines_try_self_fold1");
                                (quote!(#sf), format_ident!("absorbing1"), quote!(#brk::S1))
                            } else {
                                let sf = format_ident!("__machines_try_self_fold2");
                                (quote!(#sf), format_ident!("absorbing2"), quote!(#brk::S2))
                            };
                            let e = try_map_expr2(c, quote!(#f), inner, &iabsk, ibv, scoped_env);
                            let body = quote! {
                                match #e {
                                    ::core::ops::ControlFlow::Continue(__m) => __m,
                                    ::core::ops::ControlFlow::Break(__b) => {
                                        return ::core::ops::ControlFlow::Break(__b)
                                    }
                                }
                            };
                            match scoped[i] {
                                Guard::Scope => quote! {
                                    let #f = {
                                        let mut __g =
                                            #AC::cata::ScopeGuard::new(&mut *env);
                                        let env = __g.env();
                                        #body
                                    };
                                },
                                Guard::ScopePrev => {
                                    let Some(prev) = i.checked_sub(1).map(|p| &binds[p]) else {
                                        return quote! {};
                                    };
                                    quote! {
                                        let #f = {
                                            let __fr =
                                                #AC::cata::ScopedEnvWith::enter_with(
                                                    &mut *env, &#prev,
                                                );
                                            let mut __g =
                                                #AC::cata::ScopeGuard::from_frame(
                                                    &mut *env, __fr,
                                                );
                                            let env = __g.env();
                                            #body
                                        };
                                    }
                                }
                                Guard::Plain => quote! { let #f = #body; },
                            }
                        }
                        Shape2::Payload => quote! {},
                    }
                })
                .collect();
            try_arms[idx].push(quote! {
                #(#cfgs)* #name::#vname( #(#binds),* ) => {
                    #(#try_steps)*
                    let __v = alg.#red(&*env, #layer::#vname(#(#binds),*));
                    if alg.#absk(&__v) {
                        ::core::ops::ControlFlow::Break(#bv(__v))
                    } else {
                        ::core::ops::ControlFlow::Continue(__v)
                    }
                }
            });
        }
    }
    // A conditional variant must not be the one that gives its layer a parameter. Then the
    // layer's parameters change with the cfg, and the compiler rejects an unused one.
    errors.extend(
        conditional
            .iter()
            .filter_map(|(vname, idx, payload, holds)| {
                let layer = if *idx == 0 { &l1 } else { &l2 };
                let what = if *payload && !has_payload[*idx] {
                    "the lifetime of a payload".to_string()
                } else {
                    let s = (0..2).find(|&s| holds[s] && !uses[*idx][s])?;
                    format!("the parameter for the answers of `{}`", sorts[s])
                };
                Some(syn::Error::new_spanned(
                    vname,
                    format!(
                "this variant has a `#[cfg]`, and only this variant gives `{layer}` {what}. \
                 The parameters of `{layer}` cannot change with a cfg. Remove the `#[cfg]`, or \
                 give `{layer}` a variant without one that holds the same"
            ),
                ))
            }),
    );
    if let Some(e) = joined(errors) {
        return e.to_compile_error();
    }

    // The generic list of a layer: a lifetime when the layer borrows a payload, then one
    // parameter per sort that the layer holds.
    let params = |hp: bool,
                  u: [bool; 2],
                  lt: proc_macro2::TokenStream,
                  s1: proc_macro2::TokenStream,
                  s2: proc_macro2::TokenStream| {
        let mut ps: Vec<proc_macro2::TokenStream> = Vec::new();
        if hp {
            ps.push(lt);
        }
        if u[0] {
            ps.push(s1);
        }
        if u[1] {
            ps.push(s2);
        }
        if ps.is_empty() {
            quote!()
        } else {
            quote!(<#(#ps),*>)
        }
    };
    let gen_layer =
        |layer: &syn::Ident, variants: &Vec<proc_macro2::TokenStream>, hp: bool, u: [bool; 2]| {
            let generics = params(
                hp,
                u,
                quote!('__machines_a),
                quote!(__MachinesS1),
                quote!(__MachinesS2),
            );
            quote! {
                /// The two-hole pattern functor (generated). Its hole parameters carry
                /// the two sorts' answers, pruned to the sorts this layer holds. It
                /// borrows each payload from the tree.
                #vis enum #layer #generics { #(#variants),* }
            }
        };
    let layer1 = gen_layer(&l1, &layer_variants[0], has_payload[0], uses[0]);
    let layer2 = gen_layer(&l2, &layer_variants[1], has_payload[1], uses[1]);
    let la1 = params(
        has_payload[0],
        uses[0],
        quote!('a),
        quote!(Self::Out1),
        quote!(Self::Out2),
    );
    let la2 = params(
        has_payload[1],
        uses[1],
        quote!('a),
        quote!(Self::Out1),
        quote!(Self::Out2),
    );
    let (arms1, arms2) = (&arms[0], &arms[1]);
    let (tarms1, tarms2) = (&try_arms[0], &try_arms[1]);
    // dedup ScopedEnvWith bounds (multiple scope_prev sites of one sort)
    {
        let mut seen = std::collections::HashSet::new();
        scope_info_bounds.retain(|t| seen.insert(t.to_string()));
    }

    let (env_param, env_bound, entry_env) = if any_scoped {
        (
            quote!(&mut __MachinesEnv),
            {
                // Built outside the repetition: `quote` iterates every name inside one.
                let with = scope_info_bounds
                    .iter()
                    .map(|b| quote!(+ #AC::cata::ScopedEnvWith<#b>));
                quote!(#AC::cata::ScopedEnv #(#with)* + ?::core::marker::Sized)
            },
            quote!(env),
        )
    } else {
        (
            quote!(&__MachinesEnv),
            quote!(?::core::marker::Sized),
            quote!(env),
        )
    };
    let driver_name = if any_scoped {
        format_ident!("fold_in2")
    } else {
        format_ident!("fold2")
    };
    let try_driver_name = if any_scoped {
        format_ident!("try_fold_in2")
    } else {
        format_ident!("try_fold2")
    };
    let driver_doc = if any_scoped {
        "The mutual scoped fold (generated). The driver brackets each `#[recursive(scope)]` hole with a `Drop` guard, and the environment stays balanced on every exit."
    } else {
        "The mutual fold (generated): both sorts, one environment, and borrowed layers."
    };

    let glue = quote! {
        #layer1
        #layer2

        /// The two-sorted bottom-up algebra of this family (generated). The macro writes
        /// one such trait per family by design: it trades multirec-style generic
        /// machinery for monomorphic clarity.
        #vis trait #alg_trait<Env: ?::core::marker::Sized> {
            /// Result at the first sort.
            type Out1;
            /// Result at the second sort.
            type Out2;
            /// Reduce one layer of the first sort.
            fn #r1<'a>(&self, env: &Env, l: #l1 #la1) -> Self::Out1;
            /// Reduce one layer of the second sort.
            fn #r2<'a>(&self, env: &Env, l: #l2 #la2) -> Self::Out2;
        }

        fn __machines_self_fold1<__MachinesEnv: #env_bound, __MachinesAlg: #alg_trait<__MachinesEnv> + ?::core::marker::Sized>(
            alg: &__MachinesAlg,
            env: #env_param,
            e: &#n1,
        ) -> __MachinesAlg::Out1 {
            match e { #(#arms1),* }
        }
        fn __machines_self_fold2<__MachinesEnv: #env_bound, __MachinesAlg: #alg_trait<__MachinesEnv> + ?::core::marker::Sized>(
            alg: &__MachinesAlg,
            env: #env_param,
            e: &#n2,
        ) -> __MachinesAlg::Out2 {
            match e { #(#arms2),* }
        }

        impl #n1 {
            #[doc = #driver_doc]
            #vis fn #driver_name<__MachinesEnv: #env_bound, __MachinesAlg: #alg_trait<__MachinesEnv> + ?::core::marker::Sized>(
                &self,
                env: #env_param,
                alg: &__MachinesAlg,
            ) -> __MachinesAlg::Out1 {
                __machines_self_fold1(alg, #entry_env, self)
            }
        }
        impl #n2 {
            #[doc = #driver_doc]
            #vis fn #driver_name<__MachinesEnv: #env_bound, __MachinesAlg: #alg_trait<__MachinesEnv> + ?::core::marker::Sized>(
                &self,
                env: #env_param,
                alg: &__MachinesAlg,
            ) -> __MachinesAlg::Out2 {
                __machines_self_fold2(alg, #entry_env, self)
            }
        }

        /// The cross-sort bubble (generated). A short-circuit carries one value, and this
        /// sum is that value's type until the entry sort promotes it.
        #vis enum #brk<A, B> {
            /// Absorbed at the first sort.
            S1(A),
            /// Absorbed at the second sort.
            S2(B),
        }

        /// Absorption for this family, opted into (generated). Each predicate defaults to
        /// `false`. Each promote is required, so the macro defaults no promote to a
        /// panic.
        ///
        /// # Laws
        /// The law is bubble-form annihilation (`TwoAbsorb.Fold.Laws`). At every hole, the
        /// reduce applied to a bubble's reading at that sort equals the bubble's reading
        /// at the node's sort. For a same-sort bubble this is ordinary annihilation. For a
        /// cross-sort bubble it requires one thing more: each promote acts as a section,
        /// in the shape `reduce(promote(x)) ≡ x`. Under these laws the driver equals the
        /// plain mutual fold (`TwoAbsorb.Fold.Agree.agreeV`, `TwoAbsorb.Fold.Agree.agreeR`).
        ///
        /// The proof requires the laws for every bubble, not only for the bubbles that the
        /// driver absorbs. A version for absorbed values only is argued, not proved. On that
        /// reading, two kinds of algebra meet the law. The first absorbs at one sort alone,
        /// as a resolver whose errors live in one sort does. The second carries a shared
        /// error in a `Result`, and passes `Err` through. A lossy promote with a
        /// double-crossing bubble violates the law.
        ///
        /// Under a scoped driver the laws hold at every depth as well
        /// (`ScopedAbsorb.Fold.Laws`; `ScopedAbsorb.Fold.Agree.agreeV`,
        /// `ScopedAbsorb.Fold.Agree.agreeR`). Plainly, a bubble crosses scopes on its way
        /// out, so what licenses it cannot depend on the environment. An `Err`-passthrough
        /// is blind to depth, so it meets this too (argued).
        #vis trait #absorb_trait<Env: ?::core::marker::Sized>: #alg_trait<Env> {
            /// Is this first-sort value absorbing?
            fn absorbing1(&self, _out: &Self::Out1) -> bool {
                false
            }
            /// Is this second-sort value absorbing?
            fn absorbing2(&self, _out: &Self::Out2) -> bool {
                false
            }
            /// Carry a second-sort bubble across a first-sort entry.
            fn promote_2_to_1(&self, out: Self::Out2) -> Self::Out1;
            /// Carry a first-sort bubble across a second-sort entry.
            fn promote_1_to_2(&self, out: Self::Out1) -> Self::Out2;
        }

        fn __machines_try_self_fold1<__MachinesEnv: #env_bound, __MachinesAlg: #absorb_trait<__MachinesEnv> + ?::core::marker::Sized>(
            alg: &__MachinesAlg,
            env: #env_param,
            e: &#n1,
        ) -> ::core::ops::ControlFlow<#brk<__MachinesAlg::Out1, __MachinesAlg::Out2>, __MachinesAlg::Out1> {
            match e { #(#tarms1),* }
        }
        fn __machines_try_self_fold2<__MachinesEnv: #env_bound, __MachinesAlg: #absorb_trait<__MachinesEnv> + ?::core::marker::Sized>(
            alg: &__MachinesAlg,
            env: #env_param,
            e: &#n2,
        ) -> ::core::ops::ControlFlow<#brk<__MachinesAlg::Out1, __MachinesAlg::Out2>, __MachinesAlg::Out2> {
            match e { #(#tarms2),* }
        }

        impl #n1 {
            /// The absorbing mutual fold (generated). It short-circuits on an absorbing
            /// value of either sort, and it promotes a cross-sort bubble at this entry.
            /// The guards keep the environment balanced on the bubble path, as the
            /// `AbsorbEnv.agda` discipline requires.
            #vis fn #try_driver_name<__MachinesEnv: #env_bound, __MachinesAlg: #absorb_trait<__MachinesEnv> + ?::core::marker::Sized>(
                &self,
                env: #env_param,
                alg: &__MachinesAlg,
            ) -> __MachinesAlg::Out1 {
                match __machines_try_self_fold1(alg, #entry_env, self) {
                    ::core::ops::ControlFlow::Continue(x) => x,
                    ::core::ops::ControlFlow::Break(#brk::S1(x)) => x,
                    ::core::ops::ControlFlow::Break(#brk::S2(y)) => alg.promote_2_to_1(y),
                }
            }
        }
        impl #n2 {
            /// The absorbing mutual fold (generated), at the second sort's entry.
            #vis fn #try_driver_name<__MachinesEnv: #env_bound, __MachinesAlg: #absorb_trait<__MachinesEnv> + ?::core::marker::Sized>(
                &self,
                env: #env_param,
                alg: &__MachinesAlg,
            ) -> __MachinesAlg::Out2 {
                match __machines_try_self_fold2(alg, #entry_env, self) {
                    ::core::ops::ControlFlow::Continue(x) => x,
                    ::core::ops::ControlFlow::Break(#brk::S2(x)) => x,
                    ::core::ops::ControlFlow::Break(#brk::S1(y)) => alg.promote_1_to_2(y),
                }
            }
        }
    };
    items.push(syn::Item::Verbatim(glue));
    quote!(#m)
}

// ============================ derive(Wysiwyg) ============================

/// Derive `machines::base::Wysiwyg` structurally. The derive emits the marker impl, and it
/// emits a per-field check that the compiler runs. The check says that every field type is
/// itself `Wysiwyg`.
///
/// Plainly, a value shows nothing but its fields. So if nothing seen through a shared
/// reference to any field can change, nothing seen through a shared reference to the whole
/// can change either. Algebraically, this is the induction that the structural impls in
/// `machines::base` carry out by hand, mechanised one type at a time.
///
/// The check is not a `where` clause on the impl, and that is deliberate. A bound such as
/// `where Cell<u8>: Wysiwyg` is an assumption, so an impl that such a bound guards applies
/// to nothing, in silence. The derive asserts each field type against `Wysiwyg` in a hidden
/// const block instead. A disqualifying field, such as `Rc<RefCell<u8>>`, is then an
/// `E0277` at the derive site. The error names the field type and the missing marker. The
/// check sits in an impl block of the type, so a field type can name `Self`.
///
/// Each generic parameter receives a `Wysiwyg` bound. This is the heuristic of
/// `derive(Clone)`, and it over-constrains a parameter used in a `PhantomData` alone, as
/// `derive(Clone)` does. Write the impl by hand where that over-constraint is wrong. The
/// impl states every bound in its `where` clause, one predicate per parameter.
///
/// # Limits
/// The derive rejects a union. Which field a union holds is not visible to its type, so the
/// per-field induction does not apply to it.
#[proc_macro_derive(Wysiwyg)]
pub fn derive_wysiwyg(input: TokenStream) -> TokenStream {
    let ast = parse_macro_input!(input as DeriveInput);
    expand_wysiwyg(ast)
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

fn expand_wysiwyg(ast: DeriveInput) -> syn::Result<proc_macro2::TokenStream> {
    let name = &ast.ident;
    let field_tys: Vec<&Type> = match &ast.data {
        Data::Struct(s) => s.fields.iter().map(|f| &f.ty).collect(),
        Data::Enum(e) => e
            .variants
            .iter()
            .flat_map(|v| v.fields.iter().map(|f| &f.ty))
            .collect(),
        Data::Union(u) => {
            return Err(syn::Error::new_spanned(
                u.union_token,
                "#[derive(Wysiwyg)] does not support unions: which field is \
                 live is not visible to the type, so the per-field argument \
                 does not apply; write the impl and its justification by hand",
            ))
        }
    };
    let generics = wysiwyg_generics(&ast.generics);
    let (impl_g, ty_g, where_c) = generics.split_for_impl();
    Ok(quote! {
        #[automatically_derived]
        impl #impl_g #AC::base::Wysiwyg for #name #ty_g #where_c {}
        const _: () = {
            // Type-checked, never called: each line is the per-field
            // structural obligation, failing loudly (E0277) if unmet.
            // An impl block of the type holds the check, so a field type can name `Self`,
            // and the impl's header brings the type's implied bounds (`T: 'a` for `&'a [T]`).
            #[automatically_derived]
            impl #impl_g #name #ty_g #where_c {
                #[allow(dead_code, non_snake_case)]
                fn __machines_wysiwyg_field_check() {
                    fn __assert<__MachinesT: #AC::base::Wysiwyg + ?::core::marker::Sized>() {}
                    #( __assert::<#field_tys>(); )*
                }
            }
        };
    })
}

/// The generics of a `Wysiwyg` impl: the type's own, plus a `Wysiwyg` bound on each type
/// parameter.
///
/// Every bound goes in the `where` clause, and each parameter gets one predicate. A bound
/// that the type writes inline moves into that predicate. So clippy's
/// `multiple_bound_locations` and `type_repetition_in_bounds` find nothing in the output.
fn wysiwyg_generics(src: &syn::Generics) -> syn::Generics {
    // Whether a bounded type is the bare parameter `id`.
    let names = |ty: &Type, id: &syn::Ident| matches!(ty, Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident(id));
    let mut generics = src.clone();
    let mut moved: Vec<(syn::Ident, Vec<syn::TypeParamBound>)> = Vec::new();
    let mut moved_lt: Vec<(syn::Lifetime, Vec<syn::Lifetime>)> = Vec::new();
    // allow(loop): one pass over the parameters takes each inline bound out.
    for param in &mut generics.params {
        match param {
            syn::GenericParam::Type(t) => {
                let id = &t.ident;
                let mut bounds: Vec<syn::TypeParamBound> =
                    std::mem::take(&mut t.bounds).into_iter().collect();
                t.colon_token = None;
                bounds.push(parse_quote!(#AC::base::Wysiwyg));
                moved.push((id.clone(), bounds));
            }
            syn::GenericParam::Lifetime(l) if !l.bounds.is_empty() => {
                let bounds = std::mem::take(&mut l.bounds).into_iter().collect();
                l.colon_token = None;
                moved_lt.push((l.lifetime.clone(), bounds));
            }
            _ => {}
        }
    }
    let wc = generics.make_where_clause();
    // allow(loop): each moved bound joins the predicate of its parameter, or starts one.
    for (id, bounds) in moved {
        let found = wc.predicates.iter_mut().find_map(|p| match p {
            syn::WherePredicate::Type(pt)
                if pt.lifetimes.is_none() && names(&pt.bounded_ty, &id) =>
            {
                Some(pt)
            }
            _ => None,
        });
        match found {
            Some(pt) => pt.bounds.extend(bounds),
            None => wc.predicates.push(parse_quote!(#id: #(#bounds)+*)),
        }
    }
    // allow(loop): the same, for each lifetime parameter that had an inline bound.
    for (lt, bounds) in moved_lt {
        let found = wc.predicates.iter_mut().find_map(|p| match p {
            syn::WherePredicate::Lifetime(pl) if pl.lifetime == lt => Some(pl),
            _ => None,
        });
        match found {
            Some(pl) => pl.bounds.extend(bounds),
            None => wc.predicates.push(parse_quote!(#lt: #(#bounds)+*)),
        }
    }
    if wc.predicates.is_empty() {
        generics.where_clause = None;
    }
    generics
}

// ============================ derive(Finite) ============================

/// Derive `machines::base::Finite` for a fieldless enum. `N` is the number of variants. A
/// variant's index is its place in declaration order, and not its discriminant. `Finite`
/// requires `Copy + Eq` as well, so derive `Clone, Copy, PartialEq, Eq` beside it.
///
/// # Panics
/// `from_index(i)` with `i >= N` panics, out of bounds.
///
/// # Laws
/// The law `from_index(index(x)) == x` holds by construction. `index` is a `match` from each
/// variant to its place, and `from_index` reads the same list of variants.
///
/// # Limits
/// The derive rejects a struct, a union, and any variant with fields. It also rejects an
/// enum with a type, lifetime or const parameter. A variant with a finite field is finite too, and this derive does not count it. Write the
/// impl by hand for such a type, and test the round trip.
#[proc_macro_derive(Finite)]
pub fn derive_finite(input: TokenStream) -> TokenStream {
    let ast = parse_macro_input!(input as DeriveInput);
    expand_finite(ast)
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

fn expand_finite(ast: DeriveInput) -> syn::Result<proc_macro2::TokenStream> {
    let name = &ast.ident;
    let Data::Enum(e) = &ast.data else {
        return Err(syn::Error::new_spanned(
            name,
            "#[derive(Finite)] is for fieldless enums: write `Finite` by hand for a struct, \
             and test from_index(index(x)) == x on every value",
        ));
    };
    if !ast.generics.params.is_empty() {
        return Err(syn::Error::new_spanned(
            &ast.generics,
            "#[derive(Finite)] does not support generic enums: write the impl by hand",
        ));
    }
    if let Some(v) = e
        .variants
        .iter()
        .find(|v| !matches!(v.fields, Fields::Unit))
    {
        return Err(syn::Error::new_spanned(
            v,
            "#[derive(Finite)] counts fieldless variants only: write `Finite` by hand for a \
             variant with fields, and test from_index(index(x)) == x on every value",
        ));
    }
    let variants: Vec<&syn::Ident> = e.variants.iter().map(|v| &v.ident).collect();
    let n = variants.len();
    let places = 0..n;
    Ok(quote! {
        #[automatically_derived]
        impl #AC::base::Finite for #name {
            const N: usize = #n;
            #[inline(always)]
            fn index(self) -> usize {
                match self {
                    #( #name::#variants => #places, )*
                }
            }
            #[inline(always)]
            fn from_index(i: usize) -> Self {
                const ALL: [#name; #n] = [#( #name::#variants ),*];
                ALL[i]
            }
        }
    })
}

// ============================ tests ============================

/// The rejections of `derive(Recursive)` and `#[recursive_family]`. A test expands the macro
/// on a source text, and it reads the `compile_error!` messages in the expansion. The tests
/// in `tests/witnesses.rs` compile and run the shapes that the macros accept.
#[cfg(test)]
mod tests {
    use super::*;

    /// The expansion of `derive(Recursive)` on `src`, as text.
    fn derive(src: &str) -> String {
        expand_recursive(syn::parse_str(src).expect("the test source parses")).to_string()
    }

    /// The expansion of `#[recursive_family]` on `src`, as text.
    fn family(src: &str) -> String {
        expand_family(syn::parse_str(src).expect("the test source parses")).to_string()
    }

    /// The number of `compile_error!` calls in an expansion.
    fn errors(out: &str) -> usize {
        out.matches("compile_error").count()
    }

    /// The expansion holds exactly one error, and the error holds `needle`.
    #[track_caller]
    fn rejects(out: &str, needle: &str) {
        assert_eq!(errors(out), 1, "one error expected in: {out}");
        assert!(out.contains(needle), "`{needle}` expected in: {out}");
    }

    #[test]
    fn a_family_refuses_a_child_it_cannot_see() {
        let out = family(
            "mod f { pub enum Val { Lit, Many(std::collections::HashMap<u32, Box<Val>>) } \
                     pub enum Rel { Nil, Val(Box<Val>) } }",
        );
        rejects(
            &out,
            "`Val` is held here in a container the macro cannot see into",
        );
        // Each sort's name is checked, and a tuple is not a holder either.
        let out = family(
            "mod f { pub enum Val { Lit, Sub(Box<Rel>) } \
                     pub enum Rel { Nil, Pairs(Vec<(u32, Rel)>), Val(Box<Val>) } }",
        );
        rejects(&out, "`Rel` is held here");
        // A path to the sort is not the bare name, so the classifier sees no hole in it.
        let out = family(
            "mod f { pub enum Val { Lit, Sub(Box<self::Rel>) } \
                     pub enum Rel { Nil, Val(Box<Val>) } }",
        );
        rejects(&out, "`Rel` is held here");
        // The mark `payload` is the user's word that the field is data.
        let out = family(
            "mod f { pub enum Val { Lit, Many(#[recursive(payload)] \
                     std::collections::HashMap<u32, Box<Val>>) } \
                     pub enum Rel { Nil, Val(Box<Val>) } }",
        );
        assert_eq!(errors(&out), 0, "{out}");
    }

    #[test]
    fn the_refusal_recommends_a_holder_that_works() {
        let out = derive("enum Map { Leaf, Node(std::collections::HashMap<u32, Box<Map>>) }");
        rejects(
            &out,
            "hold the keys in a `Vec<K>` field and the children in a `Vec<Map>`",
        );
        assert!(!out.contains("Vec<(K"), "{out}");
        // The recommended shape is accepted.
        assert_eq!(
            errors(&derive("enum Map { Leaf, Node(Vec<u32>, Vec<Map>) }")),
            0
        );
    }

    #[test]
    fn a_default_is_left_out_of_the_generated_enums() {
        let out = derive("enum Tree<T = u32> { Leaf(T), Node(Box<Tree<T>>) }");
        assert_eq!(errors(&out), 0, "{out}");
        assert!(!out.contains("= u32"), "{out}");
    }

    #[test]
    fn a_family_copies_the_cfg_of_a_variant() {
        let out = family(
            "mod f { pub enum Val { Lit, #[cfg(feature = \"x\")] Gone(Box<Rel>), Sub(Box<Rel>) } \
                     pub enum Rel { Nil, Val(Box<Val>) } }",
        );
        assert_eq!(errors(&out), 0, "{out}");
        // The layer variant, the plain arm and the absorbing arm each carry the cfg, and so
        // does the variant itself.
        assert_eq!(out.matches("# [cfg (feature = \"x\")]").count(), 4, "{out}");
    }

    #[test]
    fn a_family_refuses_a_cfg_that_it_cannot_copy() {
        let rel = "pub enum Rel { Nil, Val(Box<Val>) }";
        // On a field, a cfg moves the places of the fields after it.
        let out = family(&format!(
            "mod f {{ pub enum Val {{ Lit, Sub(#[cfg(any())] u8, Box<Rel>) }} {rel} }}"
        ));
        rejects(&out, "a field of a family takes no `#[cfg]`");
        // On a sort, the cfg removes a type that the generated items name.
        let out = family(&format!(
            "mod f {{ #[cfg(all())] pub enum Val {{ Lit, Sub(Box<Rel>) }} {rel} }}"
        ));
        rejects(&out, "a sort of a family takes no `#[cfg]`");
        // A conditional variant that alone gives the layer a parameter.
        let out = family(&format!(
            "mod f {{ pub enum Val {{ Lit, #[cfg(any())] Name(String), Sub(Box<Rel>) }} {rel} }}"
        ));
        rejects(
            &out,
            "only this variant gives `ValLayer` the lifetime of a payload",
        );
        let out = family(&format!(
            "mod f {{ pub enum Val {{ Lit, #[cfg(any())] Sub(Box<Rel>) }} {rel} }}"
        ));
        rejects(&out, "the parameter for the answers of `Rel`");
        // A mark or a cfg inside a `cfg_attr` is not seen.
        let out = family(&format!(
            "mod f {{ pub enum Val {{ Lit, Sub(#[cfg_attr(all(), recursive(scope))] Box<Rel>) }} \
                     {rel} }}"
        ));
        rejects(&out, "it cannot see one inside a `cfg_attr`");
    }

    #[test]
    fn a_raw_name_gives_names_without_the_prefix() {
        let out = family(
            "mod f { pub enum r#type { Leaf, Recur(Box<r#match>) } \
                     pub enum r#match { Leaf, Recur(Box<r#type>) } }",
        );
        assert_eq!(errors(&out), 0, "{out}");
        assert!(out.contains("fn reduce_type"), "{out}");
        assert!(out.contains("trait typematchFold"), "{out}");
        let out = derive("enum r#type { r#loop(u32), Node(Box<r#type>) }");
        assert_eq!(errors(&out), 0, "{out}");
        assert!(out.contains("enum typeLayer"), "{out}");
    }

    #[test]
    fn a_family_reports_a_generated_name_that_clashes() {
        // Two sorts that differ in case alone give one method name.
        let out = family(
            "mod f { pub enum Val { Lit, Sub(Box<VAL>) } pub enum VAL { Nil, Val(Box<Val>) } }",
        );
        rejects(&out, "give one method name, `reduce_val`");
        // A sort named as the other sort's layer.
        let out = family(
            "mod f { pub enum A { Lit, Sub(Box<ALayer>) } pub enum ALayer { Nil, A(Box<A>) } }",
        );
        rejects(&out, "an item named `ALayer`");
        // An item of the module with a generated name.
        let out = family(
            "mod f { pub struct ValRelBrk; pub enum Val { Lit, Sub(Box<Rel>) } \
                     pub enum Rel { Nil, Val(Box<Val>) } }",
        );
        rejects(&out, "an item named `ValRelBrk`");
    }

    #[test]
    fn a_family_rejects_a_bad_mark() {
        let rel = "pub enum Rel { Nil, Val(Box<Val>) }";
        let bad = |field: &str| {
            family(&format!(
                "mod f {{ pub enum Val {{ Lit, Sub({field}) }} {rel} }}"
            ))
        };
        rejects(&bad("#[recursive(scoep)] Box<Rel>"), "unknown mark");
        rejects(
            &bad("#[recursive(hole = \"Box<Rel>\")] Box<Rel>"),
            "`#[derive(Recursive)]` alone",
        );
        rejects(
            &bad("#[recursive(scope = 1)] Box<Rel>"),
            "`scope` takes no value",
        );
        rejects(
            &bad("#[recursive()] Box<Rel>"),
            "this attribute holds no mark",
        );
        rejects(&bad("#[recursive] Box<Rel>"), "compile_error");
        rejects(
            &bad("#[recursive(hole, payload)] Box<Rel>"),
            "and it takes it once",
        );
        rejects(
            &bad("#[recursive(scope)] #[recursive(scope_prev)] Box<Rel>"),
            "it takes it once",
        );
        rejects(
            &bad("#[recursive(scope)] u8, Box<Rel>"),
            "this field is a payload",
        );
        rejects(
            &bad("#[recursive(scope_prev)] Box<Rel>"),
            "needs a preceding field",
        );
        rejects(
            &bad("u8, #[recursive(scope_prev)] Box<Rel>"),
            "must be a hole",
        );
        // Marks in one attribute, separated by commas.
        assert_eq!(
            errors(&bad("Box<Rel>, #[recursive(hole, scope_prev)] Box<Rel>")),
            0
        );
        // A mark on a variant has no meaning.
        let out = family(&format!(
            "mod f {{ pub enum Val {{ Lit, #[recursive(scope)] Sub(Box<Rel>) }} {rel} }}"
        ));
        rejects(&out, "goes on a field");
        // Each bad attribute is reported, and not the first alone.
        let out = bad("#[recursive(scoep)] Box<Rel>, #[recursive(paylod)] u8");
        assert_eq!(errors(&out), 2, "{out}");
    }

    #[test]
    fn the_derive_rejects_a_bad_mark() {
        let bad = |field: &str| derive(&format!("enum E {{ Lit, Node({field}), Sub(Box<E>) }}"));
        rejects(
            &bad("#[recursive(hole = 17)] Box<E>"),
            "takes the type as a string",
        );
        rejects(
            &bad("#[recursive(hole = \"Box<\")] Box<E>"),
            "this string is not a type",
        );
        rejects(&bad("#[recursive(scoep)] Box<E>"), "unknown mark");
        rejects(
            &bad("#[recursive(scope_prev)] Box<E>"),
            "`#[recursive_family]` alone",
        );
        rejects(
            &bad("#[recursive(payload = true)] u8"),
            "`payload` takes no value",
        );
        rejects(
            &bad("#[recursive(hole)] #[recursive(payload)] u8"),
            "and it takes it once",
        );
        rejects(&bad("#[recursive(scope)] u8"), "this field is a payload");
        rejects(
            &bad("#[recursive(scope, payload)] Box<E>"),
            "this field is a payload",
        );
        assert_eq!(errors(&bad("#[recursive(scope)] Box<E>")), 0);
        assert_eq!(errors(&bad("#[recursive(hole = \"Box<E>\")] Box<E>")), 0);
        // A mark on the enum or on a variant has no meaning.
        rejects(
            &derive("#[recursive(hole)] enum E { Lit, Sub(Box<E>) }"),
            "goes on a field",
        );
        rejects(
            &derive("enum E { Lit, #[recursive(payload)] Sub(Box<E>) }"),
            "goes on a field",
        );
        // Each bad attribute is reported, in every variant.
        let out =
            derive("enum E { A(#[recursive(scoep)] Box<E>), B(#[recursive(hole = 1)] Box<E>) }");
        assert_eq!(errors(&out), 2, "{out}");
    }

    #[test]
    fn a_path_that_contains_dyn_is_not_a_trait_object() {
        // `dynamic` is a module name. The map hides its children, so the derive refuses it.
        let out = derive("enum E { Leaf(u32), Many(dynamic::BTreeMap<u32, E>) }");
        rejects(
            &out,
            "`E` is held here in a container the macro cannot see into",
        );
        // A trait object next to a hidden child does not excuse the child.
        let out = derive("enum E { Leaf(u32), Many((Box<dyn Fn()>, Vec<(u32, E)>)) }");
        rejects(&out, "`E` is held here");
        // The enum named only inside a trait object is the positivity check's, not an error.
        let out = derive("enum E { Leaf(u32), One(Box<E>), F(Box<dyn Fn(&E) -> u32>) }");
        assert_eq!(errors(&out), 0, "{out}");
        assert!(out.contains("__machines_positivity_suspect"), "{out}");
        // A name that only contains the enum's name is not the enum.
        let out = derive("enum E { Leaf(u32), One(Box<E>), F(Box<dyn Fn(Ex) -> u32>) }");
        assert!(!out.contains("__machines_positivity_suspect"), "{out}");
    }
}
