//! The derive macros of the `machines` crate: `Recursive`, `recursive_family`, `Wysiwyg`
//! and `Finite`.
//!
//! * `#[derive(Recursive)]` on one enum gives that enum a pattern functor and a fold
//!   driver, so a fold over the tree needs no recursion written by hand.
//! * `#[recursive_family]` on a module of exactly two enums gives the same for two sorts
//!   that name each other.
//! * `#[derive(Wysiwyg)]` marks a type whose value shows nothing but its fields.
//! * `#[derive(Finite)]` numbers the variants of a fieldless enum.
//!
//! ## `#[derive(Recursive)]`, borrowed edition
//!
//! The generated `fold` takes `&self`, so the tree survives the fold. Payloads reach the
//! algebra as `&'a P`. The derive adds no bound at all: no `Clone` bound, and no `Comonoid`
//! bound. A `Comonoid` type can copy a value on purpose. Plainly, the fold copies no payload
//! on the reader's behalf. Algebraically, Rust is affine: a value may be dropped, and it may
//! not be copied for free. So duplication is the algebra's decision at the leaf, and it
//! costs only when the algebra keeps a payload.
//!
//! A hole is any single-argument wrapper chain that ends in `Self`.
//! `machines::cata::Holes` resolves the chain. A custom owning pointer with a `Holes` impl
//! works as a plain field, and it needs no attribute. If a wrapper lacks an impl the
//! generated code needs, the compiler names the missing trait.
//!
//! Four attributes change how the classifier reads a field:
//!
//! * `#[recursive(hole)]` marks an opaque field type with no syntactic `Self`, such as a
//!   handle or a newtyped id.
//! * `#[recursive(hole = "Vec<Box<Expr>>")]` names the de-aliased type of such a field.
//! * `#[recursive(payload)]` marks a field as a payload, and it silences the positivity
//!   warning.
//! * `#[recursive(scope)]` marks a hole that the driver brackets with a scope guard.
//!
//! A shared-arena handle does not fit `Holes` at all. Read the owning-against-denoting note
//! on that trait, and write `Recursive` by hand. `examples/arena.rs` is the worked witness.
//!
//! The wrapper-chain classifier walks `syn::Type` by plain recursion. It walked it with the
//! library's own `cata::Recursor`, which was a catamorphism over `syn::Type`: one fold over
//! a whole tree, where each node's value comes from its children's values. That made this
//! proc-macro depend on the library, and a proc-macro the library depends on cannot depend
//! on the library in turn. The library re-exports these macros behind its `derive` feature
//! instead, so a reader names one crate.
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
use syn::{parse_macro_input, parse_quote, Data, DeriveInput, Fields, Type};


/// The path every expansion names the library by.
///
/// One path serves: `::machines`. An earlier version of this crate read the path from the
/// user's `Cargo.toml`. A crate then had two libraries to choose between: this one, and the
/// separate `ztd` crate. The expansion had to name whichever of the two the user depended
/// on. The `ztd` crate is now this library's own `mtd` module, so the choice is gone.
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

/// Reads one field's type as a wrapper chain that ends in `Self`, as a bare `Self`, or as
/// a payload.
///
/// The walk is three cases deep and it recurses directly. It used the library's own
/// `machines::cata::Recursor`, which made this proc-macro depend on the
/// library. The library can then not depend on this crate, so it could not re-export these
/// macros behind a feature. A plain function costs the demonstration and buys the
/// re-export.
fn classify(me: &syn::Ident, node: &Type) -> Shape {
    match node {
        Type::Path(tp) => {
            if tp.qself.is_none()
                && tp.path.segments.len() == 1
                && tp.path.segments[0].ident == *me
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

/// The layer type of a hole: nested `<W as Holes<E>>::Mapped<..>` projections.
fn mapped_ty(chain: &[(Type, Type)]) -> proc_macro2::TokenStream {
    match chain {
        [] => quote!(T),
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
/// # Examples
/// `machines::cata` holds the worked examples. `examples/arena.rs` writes the trait by hand,
/// for a tree whose holes are arena handles.
///
/// # Limits
/// A recursive field sits behind a pointer or a container that implements
/// `machines::cata::Holes`. The derive rejects a field whose type is the enum itself.
///
/// The derive rejects a lifetime parameter on the enum.
#[proc_macro_derive(Recursive, attributes(recursive))]
pub fn derive_recursive(input: TokenStream) -> TokenStream {
    let ast = parse_macro_input!(input as DeriveInput);
    let name = &ast.ident;
    let vis = &ast.vis;
    if ast.generics.lifetimes().next().is_some() {
        return syn::Error::new_spanned(
            &ast.generics,
            "lifetime-generic enums unsupported: the biased split's \
             continuation requires 'static (a bounded-HRTB language gap; \
             see the walls)",
        )
        .to_compile_error()
        .into();
    }
    if ast.generics.const_params().next().is_some() {
        return syn::Error::new_spanned(&ast.generics, "const generics unsupported (v1)")
            .to_compile_error()
            .into();
    }
    let (impl_g, ty_g, where_c) = ast.generics.split_for_impl();
    let ep: Vec<_> = ast
        .generics
        .type_params()
        .map(|p| p.ident.clone())
        .collect();
    let epb: Vec<_> = ast.generics.type_params().cloned().collect(); // with bounds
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
    let impl_g_env = quote!(<#(#ep,)* Env, Alg>);
    // the biased split's HRTB needs every enum param 'static (the same
    // bounded-HRTB wall, now visible through generics) — stated at the
    // RecursiveOwned impl, where where-clauses may exceed the trait's
    let owned_where = {
        let user = ast.generics.where_clause.as_ref().map(|w| {
            let p = &w.predicates;
            quote!(#p,)
        });
        if ep.is_empty() && user.is_none() {
            quote!()
        } else {
            quote!(where #user #(#ep: 'static,)*)
        }
    };
    let layer_decl = |hp: bool| {
        if hp {
            quote!(<'a, #(#epb,)* T>)
        } else {
            quote!(<#(#epb,)* T>)
        }
    };
    let impl_g_env_scoped = quote!(<#(#ep,)* Env, Alg>);
    let inner_where = match &ast.generics.where_clause {
        Some(w) => {
            let preds = &w.predicates;
            quote!(#preds, #(#ep_bounds)*)
        }
        None => quote!(#(#ep_bounds)*),
    };
    let inner_where_owned = quote!(#inner_where #(#ep: 'static,)*);
    // GAT sharp edge: `Self: 'a` does not decompose for impl-assoc WF;
    // the outlives must be written (and is then accepted as implied)
    let gat_where = if ep.is_empty() {
        quote!()
    } else {
        quote!(where #(#ep: 'a,)*)
    };
    let layer = format_ident!("{}Layer", name);
    let owned = format_ident!("{}LayerOwned", name);
    let Data::Enum(en) = &ast.data else {
        return syn::Error::new_spanned(&ast, "derive(Recursive): enums only")
            .to_compile_error()
            .into();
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

    // allow(loop): one pass over the variants fills the lists of generated code together.
    for v in &en.variants {
        let vname = &v.ident;
        let (fields_vec, braces): (Vec<&syn::Field>, bool) = match &v.fields {
            Fields::Unnamed(f) => (f.unnamed.iter().collect(), false),
            Fields::Named(f) => (f.named.iter().collect(), true),
            Fields::Unit => {
                layer_variants.push(quote! { #vname });
                owned_variants.push(quote! { #vname });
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
        // token-level classifier cannot see. #[recursive(payload)] forces
        // payload (e.g. quoted/unevaluated subtrees that are data, not
        // structure).
        let mut forced_err = None;
        let info: Vec<(Shape, &Type)> = fields_vec
            .iter()
            .map(|f| {
                let mut forced: Option<&str> = None;
                let mut via: Option<Type> = None;
                // allow(loop): the last `#[recursive]` attribute wins; a bad one is the error.
                for a in &f.attrs {
                    if a.path().is_ident("recursive") {
                        if let Ok(id) = a.parse_args::<syn::Ident>() {
                            match id {
                                i if i == "hole" => forced = Some("hole"),
                                i if i == "payload" => forced = Some("payload"),
                                i if i == "scope" => {}
                                _ => {
                                    forced_err = Some(syn::Error::new_spanned(
                                        a,
                                        "expected #[recursive(hole|payload|scope|hole = \"Type\")]",
                                    ));
                                }
                            }
                        } else if let Ok(nv) = a.parse_args::<syn::MetaNameValue>() {
                            // #[recursive(hole = "Vec<Box<Expr>>")] — claim a
                            // de-aliased type; nominal equality makes the
                            // generated trait paths line up with the real field
                            if nv.path.is_ident("hole") {
                                if let syn::Expr::Lit(syn::ExprLit {
                                    lit: syn::Lit::Str(s),
                                    ..
                                }) = &nv.value
                                {
                                    match syn::parse_str::<Type>(&s.value()) {
                                        Ok(t) => via = Some(t),
                                        Err(_) => {
                                            forced_err = Some(syn::Error::new_spanned(
                                                a,
                                                "hole = \"…\": not a parseable type",
                                            ));
                                        }
                                    }
                                }
                            }
                        } else {
                            forced_err = Some(syn::Error::new_spanned(
                                a,
                                "expected #[recursive(hole|payload|scope|hole = \"Type\")]",
                            ));
                        }
                    }
                }
                let classified_by_default = forced.is_none() && via.is_none();
                let ty_of_field = &f.ty;
                let shape = if let Some(claimed) = via {
                    match classify(name, &claimed) {
                        Shape::Chain(c) => Shape::Chain(c),
                        _ => {
                            forced_err = Some(syn::Error::new_spanned(
                                &f.ty,
                                "hole = \"…\": claimed type is not a hole chain",
                            ));
                            Shape::Payload
                        }
                    }
                } else {
                    match forced {
                        Some("hole") => {
                            let me: Type = parse_quote!(#name #ty_g);
                            Shape::Chain(vec![(f.ty.clone(), me)])
                        }
                        Some("payload") => Shape::Payload,
                        _ => classify(name, &f.ty),
                    }
                };
                // A field that holds the type itself where no hole is seen would be skipped by
                // every fold: refused, not skipped. (Behind `dyn`, it is the positivity check's.)
                if classified_by_default
                    && matches!(shape, Shape::Payload)
                    && mentions(&quote!(#ty_of_field), name)
                    && !quote!(#ty_of_field).to_string().contains("dyn")
                {
                    forced_err = Some(syn::Error::new_spanned(
                        &f.ty,
                        format!(
                            "`{name}` is held here in a container the derive cannot see into, \
                             so every fold would skip these children. A map's children \
                             (`HashMap<_, {name}>`) come in no order, which a tree fold would need \
                             and does not check yet. Hold them in a `Vec`, `Box` or `Option` \
                             (`Vec<({{key}}, {name})>`), give the container a `Holes` impl and mark \
                             the field `#[recursive(hole)]`, or mark it `#[recursive(payload)]` \
                             if it is data, not structure"
                        ),
                    ));
                }
                if matches!(shape, Shape::Payload) {
                    let tyt = {
                        let t = &f.ty;
                        quote!(#t).to_string()
                    };
                    if tyt.contains("dyn") && tyt.contains(&name.to_string()) {
                        positivity_suspects.push(syn::spanned::Spanned::span(&f.ty));
                    }
                }
                (shape, &f.ty)
            })
            .collect();
        if let Some(e) = forced_err {
            return e.to_compile_error().into();
        }
        // Only PLAIN-forced holes bypass the
        // whitelist — and they bypass it CONSERVATIVELY. An opted-in hole
        // has an unknown container, and the stated policy (consuming only
        // when known-movable) applies to it most of all: shared handles
        // (arena indices, Arc) must not be forced to supply `HolesMove`.
        // Via-form and scoped fields have real container chains; the
        // whitelist judges those like any other field (fixes the latent
        // scope-skip in the same stroke).
        let plain_forced: Vec<bool> = fields_vec
            .iter()
            .map(|f| {
                f.attrs.iter().any(|a| {
                    a.path().is_ident("recursive")
                        && a.parse_args::<syn::Ident>().is_ok_and(|i| i == "hole")
                })
            })
            .collect();
        let scoped_fields: Vec<bool> = fields_vec
            .iter()
            .map(|f| {
                f.attrs.iter().any(|a| {
                    a.path().is_ident("recursive")
                        && a.parse_args::<syn::Ident>()
                            .map(|i| i == "scope")
                            .unwrap_or(false)
                })
            })
            .collect();
        if scoped_fields.iter().any(|&s| s) {
            any_scoped = true;
        }
        if let Some((_, ty)) = info.iter().find(|(s, _)| matches!(s, Shape::Bare)) {
            return syn::Error::new_spanned(
                ty,
                "derive(Recursive): a recursive field must sit behind a pointer \
                 or container implementing machines::cata::Holes",
            )
            .to_compile_error()
            .into();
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
        let binds: Vec<syn::Ident> = fields_vec
            .iter()
            .enumerate()
            .map(|(i, f)| f.ident.clone().unwrap_or_else(|| format_ident!("f{}", i)))
            .collect();
        // syntax helpers: shorthand `{ a, b }` works for both matching and
        // same-name construction; explicit `{ a: e }` only for renames
        let pat = |xs: &[syn::Ident]| -> proc_macro2::TokenStream {
            if braces {
                quote! { { #(#xs),* } }
            } else {
                quote! { ( #(#xs),* ) }
            }
        };
        let ctor_with = |names: &[syn::Ident], es: &[proc_macro2::TokenStream]| {
            if braces {
                quote! { { #(#names: #es),* } }
            } else {
                quote! { ( #(#es),* ) }
            }
        };
        let pb = pat(&binds);

        let tys: Vec<_> = info
            .iter()
            .map(|(s, ty)| match s {
                Shape::Chain(c) => mapped_ty(c),
                _ => {
                    has_payload = true;
                    quote!(&'a #ty)
                }
            })
            .collect();
        let lv = ctor_with(&binds, &tys);
        layer_variants.push(quote! { #vname #lv });
        // owned layer variant: same holes, payloads by value
        let otys: Vec<_> = info
            .iter()
            .map(|(s, ty)| match s {
                Shape::Chain(c) => mapped_ty(c),
                _ => quote!(#ty),
            })
            .collect();
        let ov = ctor_with(&binds, &otys);
        owned_variants.push(quote! { #vname #ov });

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
        let (ca, cb) = (ctor_with(&binds, &las_ts), ctor_with(&binds, &lbs_ts));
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
        let cc = ctor_with(&binds, &cons);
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
        let (bv, orb) = (
            ctor_with(&binds, &borrowed_view),
            ctor_with(&binds, &owned_rebuild),
        );
        split_arms.push(quote! {
            #owned::#vname #pb => {
                #(#split_stmts)*
                let __o = k(#layer::#vname #bv);
                (#owned::#vname #orb, __o)
            }
        });
    }

    if hole_count == 0 {
        return syn::Error::new_spanned(
            &ast.ident,
            "derive(Recursive): no recursive positions found \
             (expected a field like Box<Self>, Vec<Self>, or W<Self> with W: Holes)",
        )
        .to_compile_error()
        .into();
    }

    let layer_decl_toks = layer_decl(has_payload);
    // borrowed layers hold `&'a P`: every enum type param must outlive 'a
    let layer_where = {
        let user = ast.generics.where_clause.as_ref().map(|w| {
            let p = &w.predicates;
            quote!(#p,)
        });
        if has_payload && !ep.is_empty() {
            quote!(where #user #(#ep: 'a,)*)
        } else if user.is_some() {
            quote!(where #user)
        } else {
            quote!()
        }
    };
    let (_layer_generics, layer_args, layer_ab, layer_a, layer_b, layer_bx) = if has_payload {
        (
            quote!(<'a, #(#ep,)* T>),
            quote!(<'a, #(#ep,)* T>),
            quote!(<'a, #(#ep,)* (A, B)>),
            quote!(<'a, #(#ep,)* A>),
            quote!(<'a, #(#ep,)* B>),
            quote!(<'x, #(#ep,)* B>),
        )
    } else {
        (
            quote!(<#(#ep,)* T>),
            quote!(<#(#ep,)* T>),
            quote!(<#(#ep,)* (A, B)>),
            quote!(<#(#ep,)* A>),
            quote!(<#(#ep,)* B>),
            quote!(<#(#ep,)* B>),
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
            #[deprecated(note = "machines: payload mentions `dyn ... Self ...` — \
                possible non-positive occurrence; folds over values built from \
                such payloads may not terminate (no positivity checker exists; \
                see examples/walls.rs). Silence with #[recursive(payload)] if \
                intentional.")]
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
            /// absorption `Break` and on a panic alike. Algebraically, that `Drop` guard
            /// is the shape `naive-leaks`, `balG` and `agree` mandate in
            /// `agda/AbsorbEnv.agda`. Field order is scoping order, so the order is
            /// contract. An algebra still reads `&Env`, and only the driver moves it.
            #vis fn fold_in<Env, Alg>(&self, env: &mut Env, alg: &Alg) -> Alg::Out
            where
                Env: #AC::cata::ScopedEnv + ?Sized,
                Alg: #AC::cata::FoldAlg<#name #ty_g, Env> + ?Sized,
            {
                fn self_fold #impl_g_env_scoped (
                    alg: &Alg,
                    env: &mut Env,
                    e: &#name #ty_g,
                ) -> ::core::ops::ControlFlow<Alg::Out, Alg::Out>
                where
                    Env: #AC::cata::ScopedEnv + ?Sized,
                    Alg: #AC::cata::FoldAlg<#name #ty_g, Env> + ?Sized,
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
            #vis fn fold<Env: ?Sized, Alg>(&self, env: &Env, alg: &Alg) -> Alg::Out
            where
                Alg: #AC::cata::FoldAlg<#name #ty_g, Env> + ?Sized,
            {
                fn self_fold #impl_g_env (
                    alg: &Alg,
                    env: &Env,
                    e: &#name #ty_g,
                ) -> ::core::ops::ControlFlow<Alg::Out, Alg::Out>
                where
                    Env: ?Sized,
                    Alg: #AC::cata::FoldAlg<#name #ty_g, Env> + ?Sized,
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
            #vis enum #owned<#(#epb,)* T> #where_c { #(#owned_variants),* }

            impl #impl_g #AC::cata::RecursiveOwned for #name #ty_g #owned_where {
                type LayerOwned<T> = #owned<#(#ep,)* T>;
                fn embed(layer: #owned<#(#ep,)* #name #ty_g>) -> #name #ty_g {
                    match layer { #(#embed_arms),* }
                }
                fn split_with<A, B, O>(
                    layer: #owned<#(#ep,)* (A, B)>,
                    k: &dyn for<'x> Fn(#layer #layer_bx) -> O,
                ) -> (#owned<#(#ep,)* A>, O)
                where
                    Self: Sized + 'static,
                    B: 'static,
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
                /// token instead, as `examples/hylo.rs` does.
                #vis fn into_fold<Env: ?Sized, Alg>(self, env: &Env, alg: &Alg) -> Alg::Out
                where
                    Alg: #AC::cata::IntoFoldAlg<#name #ty_g, Env> + ?Sized,
                {
                    fn self_fold #impl_g_env (
                        alg: &Alg,
                        env: &Env,
                        e: #name #ty_g,
                    ) -> ::core::ops::ControlFlow<Alg::Out, Alg::Out>
                    where
                        Env: ?Sized,
                        Alg: #AC::cata::IntoFoldAlg<#name #ty_g, Env> + ?Sized,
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
            type Layer<'a, T> = #layer #layer_args #gat_where;
            fn unzip<'a, A, B>(
                l: #layer #layer_ab,
            ) -> (#layer #layer_a, #layer #layer_b)
            where
                Self: 'a,
            {
                match l { #(#unzip_arms),* }
            }
        }

        impl #impl_g #name #ty_g #where_c {
            #borrowed_fold

        }
    }
    .into()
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
        .flat_map(|f| &f.attrs)
        .any(|a| {
            a.path().is_ident("recursive")
                && a.parse_args::<syn::Ident>()
                    .is_ok_and(|id| id == "scope" || id == "scope_prev")
        })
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
/// a panic alike. Algebraically, that is the `AbsorbEnv.agda` discipline, under the names
/// `naive-leaks`, `balG` and `agree`. Otherwise the drivers are `fold2` and `try_fold2`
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
/// # Limits
/// A family holds exactly two sorts. The macro rejects a module with any other number of
/// enums.
///
/// A variant is a tuple variant or a unit variant. The macro rejects a variant with named
/// fields.
///
/// The drivers borrow the tree. No consuming mutual driver exists, so a two-sort family has
/// no counterpart to `into_fold`.
#[proc_macro_attribute]
pub fn recursive_family(
    _attr: proc_macro::TokenStream,
    item: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let mut m = parse_macro_input!(item as ItemMod);
    let Some((_, items)) = m.content.as_mut() else {
        return syn::Error::new_spanned(&m, "recursive_family needs an inline module")
            .to_compile_error()
            .into();
    };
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
            .to_compile_error()
            .into();
    }
    let (n1, n2) = (enums[0].ident.clone(), enums[1].ident.clone());
    let (l1, l2) = (format_ident!("{}Layer", n1), format_ident!("{}Layer", n2));
    let alg_trait = format_ident!("{}{}Fold", n1, n2);
    let absorb_trait = format_ident!("{}{}Absorb", n1, n2);
    let brk = format_ident!("{}{}Brk", n1, n2);
    let (r1, r2) = (
        format_ident!("reduce_{}", n1.to_string().to_lowercase()),
        format_ident!("reduce_{}", n2.to_string().to_lowercase()),
    );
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

    // allow(loop): one pass over the family's enums fills the lists of generated code together.
    for (idx, en) in enums.iter_mut().enumerate() {
        let name = en.ident.clone();
        let layer = if idx == 0 { &l1 } else { &l2 };
        let self_fold = [format_ident!("self_fold1"), format_ident!("self_fold2")];
        // allow(loop): one pass over the variants fills the lists of generated code together.
        for v in &mut en.variants {
            let vname = &v.ident;
            let fields = match &mut v.fields {
                Fields::Unit => {
                    layer_variants[idx].push(quote! { #vname });
                    let red = if idx == 0 { &r1 } else { &r2 };
                    arms[idx].push(quote! {
                        #name::#vname => alg.#red(&*env, #layer::#vname)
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
                        #name::#vname => {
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
                    return syn::Error::new_spanned(vname, "named fields unsupported (v1)")
                        .to_compile_error()
                        .into();
                }
            };
            let mut shapes = Vec::new();
            let mut scoped = Vec::new();
            // allow(loop): reads each field's attributes and records its shape and scope.
            for f in &mut fields.unnamed {
                let mut forced: Option<&str> = None;
                let mut sc = 0u8; // 0 plain, 1 scope, 2 scope_prev
                                  // allow(loop): the last `#[recursive]` attribute of a field wins.
                for a in &f.attrs {
                    if a.path().is_ident("recursive") {
                        if let Ok(id) = a.parse_args::<syn::Ident>() {
                            if id == "hole" {
                                forced = Some("hole");
                            }
                            if id == "payload" {
                                forced = Some("payload");
                            }
                            if id == "scope" {
                                sc = 1;
                                any_scoped = true;
                            }
                            if id == "scope_prev" {
                                sc = 2;
                                any_scoped = true;
                            }
                        }
                    }
                }
                // attribute macros must strip helper attrs from the output
                f.attrs.retain(|a| !a.path().is_ident("recursive"));
                let shape = match forced {
                    Some("payload") => Shape2::Payload,
                    Some("hole") => {
                        // literal field type, sort = whichever ident it names;
                        // default to self-sort when opaque
                        match classify2(&f.ty, &n1, &n2) {
                            Shape2::Chain(_, s) => Shape2::Chain(vec![], s),
                            Shape2::Payload => {
                                let s = if idx == 0 { Sort::S1 } else { Sort::S2 };
                                Shape2::Chain(vec![], s)
                            }
                        }
                    }
                    _ => classify2(&f.ty, &n1, &n2),
                };
                // forced hole: depth-1 with literal type
                let shape = if forced == Some("hole") {
                    if let Shape2::Chain(_, s) = shape {
                        let elem: Type = if s == Sort::S1 {
                            syn::parse_quote!(#n1)
                        } else {
                            syn::parse_quote!(#n2)
                        };
                        Shape2::Chain(vec![(f.ty.clone(), elem)], s)
                    } else {
                        shape
                    }
                } else {
                    shape
                };
                if let Shape2::Chain(_, s) = &shape {
                    uses[idx][if *s == Sort::S1 { 0 } else { 1 }] = true;
                }
                shapes.push((shape, f.ty.clone()));
                scoped.push(sc);
            }
            let binds: Vec<_> = (0..shapes.len()).map(|i| format_ident!("f{}", i)).collect();
            let tys: Vec<_> = shapes
                .iter()
                .map(|(s, ty)| match s {
                    Shape2::Chain(c, sort) => {
                        let leaf = if *sort == Sort::S1 {
                            quote!(S1)
                        } else {
                            quote!(S2)
                        };
                        mapped_ty2(c, &leaf)
                    }
                    Shape2::Payload => {
                        has_payload[idx] = true;
                        quote!(&'a #ty)
                    }
                })
                .collect();
            layer_variants[idx].push(quote! { #vname( #(#tys),* ) });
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
                                1 => quote! {
                                    let #f = {
                                        let mut __g = #AC::cata::ScopeGuard::new(&mut *env);
                                        let env = __g.env();
                                        #e
                                    };
                                },
                                2 => {
                                    if i == 0 {
                                        return syn::Error::new_spanned(
                                            vname,
                                            "scope_prev needs a preceding field to draw from",
                                        )
                                        .to_compile_error();
                                    }
                                    let Shape2::Chain(pc, ps) = &shapes[i - 1].0 else {
                                        return syn::Error::new_spanned(
                                            vname,
                                            "scope_prev: the preceding field must be a hole \
                                         (its folded value feeds the frame)",
                                        )
                                        .to_compile_error();
                                    };
                                    let leaf = if *ps == Sort::S1 {
                                        quote!(A::Out1)
                                    } else {
                                        quote!(A::Out2)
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
                                _ => quote! { let #f = #e; },
                            }
                        }
                        Shape2::Payload => quote! {},
                    }
                })
                .collect();
            let red = if idx == 0 { &r1 } else { &r2 };
            arms[idx].push(quote! {
                #name::#vname( #(#binds),* ) => {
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
                                let sf = format_ident!("try_self_fold1");
                                (quote!(#sf), format_ident!("absorbing1"), quote!(#brk::S1))
                            } else {
                                let sf = format_ident!("try_self_fold2");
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
                                1 => quote! {
                                    let #f = {
                                        let mut __g =
                                            #AC::cata::ScopeGuard::new(&mut *env);
                                        let env = __g.env();
                                        #body
                                    };
                                },
                                2 => {
                                    let prev = &binds[i - 1];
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
                                _ => quote! { let #f = #body; },
                            }
                        }
                        Shape2::Payload => quote! {},
                    }
                })
                .collect();
            try_arms[idx].push(quote! {
                #name::#vname( #(#binds),* ) => {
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

    let params =
        |hp: bool, u: [bool; 2], s1: proc_macro2::TokenStream, s2: proc_macro2::TokenStream| {
            let mut ps: Vec<proc_macro2::TokenStream> = Vec::new();
            if hp {
                ps.push(quote!('a));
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
            let generics = params(hp, u, quote!(S1), quote!(S2));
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
        quote!(Self::Out1),
        quote!(Self::Out2),
    );
    let la2 = params(
        has_payload[1],
        uses[1],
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
            quote!(&mut Env),
            {
                // Built outside the repetition: `quote` iterates every name inside one.
                let with = scope_info_bounds
                    .iter()
                    .map(|b| quote!(+ #AC::cata::ScopedEnvWith<#b>));
                quote!(#AC::cata::ScopedEnv #(#with)* + ?Sized)
            },
            quote!(env),
        )
    } else {
        (quote!(&Env), quote!(?Sized), quote!(env))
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
        #vis trait #alg_trait<Env: ?Sized> {
            /// Result at the first sort.
            type Out1;
            /// Result at the second sort.
            type Out2;
            /// Reduce one layer of the first sort.
            fn #r1<'a>(&self, env: &Env, l: #l1 #la1) -> Self::Out1;
            /// Reduce one layer of the second sort.
            fn #r2<'a>(&self, env: &Env, l: #l2 #la2) -> Self::Out2;
        }

        fn self_fold1<Env: #env_bound, A: #alg_trait<Env> + ?Sized>(
            alg: &A,
            env: #env_param,
            e: &#n1,
        ) -> A::Out1 {
            match e { #(#arms1),* }
        }
        fn self_fold2<Env: #env_bound, A: #alg_trait<Env> + ?Sized>(
            alg: &A,
            env: #env_param,
            e: &#n2,
        ) -> A::Out2 {
            match e { #(#arms2),* }
        }

        impl #n1 {
            #[doc = #driver_doc]
            #vis fn #driver_name<Env: #env_bound, A: #alg_trait<Env> + ?Sized>(
                &self,
                env: #env_param,
                alg: &A,
            ) -> A::Out1 {
                self_fold1(alg, #entry_env, self)
            }
        }
        impl #n2 {
            #[doc = #driver_doc]
            #vis fn #driver_name<Env: #env_bound, A: #alg_trait<Env> + ?Sized>(
                &self,
                env: #env_param,
                alg: &A,
            ) -> A::Out2 {
                self_fold2(alg, #entry_env, self)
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
        /// The law is bubble-form annihilation (`TwoAbsorb.agda`, T-X). At every hole, the
        /// reduce applied to a bubble's reading at that sort equals the bubble's reading
        /// at the node's sort. For a same-sort bubble this is ordinary annihilation. For a
        /// cross-sort bubble it requires one thing more: each promote acts as a section on
        /// an absorbed value, in the shape `reduce(promote(x)) ≡ x`.
        ///
        /// Two kinds of algebra satisfy the law vacuously. The first absorbs at one sort
        /// alone, as a resolver whose errors live in one sort does. The second carries a
        /// shared error in a `Result`, and passes `Err` through. A lossy promote with a
        /// double-crossing bubble violates the law. The proof found that obligation, and
        /// the documents did not.
        ///
        /// Under a scoped driver the annihilation is uniform in the environment as well
        /// (`ScopedAbsorb.agda`, T2X). Plainly, a bubble crosses scopes on its way out, so
        /// what licenses it cannot depend on the environment. An `Err`-passthrough is
        /// blind to depth, so it meets this too.
        #vis trait #absorb_trait<Env: ?Sized>: #alg_trait<Env> {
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

        fn try_self_fold1<Env: #env_bound, A: #absorb_trait<Env> + ?Sized>(
            alg: &A,
            env: #env_param,
            e: &#n1,
        ) -> ::core::ops::ControlFlow<#brk<A::Out1, A::Out2>, A::Out1> {
            match e { #(#tarms1),* }
        }
        fn try_self_fold2<Env: #env_bound, A: #absorb_trait<Env> + ?Sized>(
            alg: &A,
            env: #env_param,
            e: &#n2,
        ) -> ::core::ops::ControlFlow<#brk<A::Out1, A::Out2>, A::Out2> {
            match e { #(#tarms2),* }
        }

        impl #n1 {
            /// The absorbing mutual fold (generated). It short-circuits on an absorbing
            /// value of either sort, and it promotes a cross-sort bubble at this entry.
            /// The guards keep the environment balanced on the bubble path, as the
            /// `AbsorbEnv.agda` discipline requires.
            #vis fn #try_driver_name<Env: #env_bound, A: #absorb_trait<Env> + ?Sized>(
                &self,
                env: #env_param,
                alg: &A,
            ) -> A::Out1 {
                match try_self_fold1(alg, #entry_env, self) {
                    ::core::ops::ControlFlow::Continue(x) => x,
                    ::core::ops::ControlFlow::Break(#brk::S1(x)) => x,
                    ::core::ops::ControlFlow::Break(#brk::S2(y)) => alg.promote_2_to_1(y),
                }
            }
        }
        impl #n2 {
            /// The absorbing mutual fold (generated), at the second sort's entry.
            #vis fn #try_driver_name<Env: #env_bound, A: #absorb_trait<Env> + ?Sized>(
                &self,
                env: #env_param,
                alg: &A,
            ) -> A::Out2 {
                match try_self_fold2(alg, #entry_env, self) {
                    ::core::ops::ControlFlow::Continue(x) => x,
                    ::core::ops::ControlFlow::Break(#brk::S2(x)) => x,
                    ::core::ops::ControlFlow::Break(#brk::S1(y)) => alg.promote_1_to_2(y),
                }
            }
        }
    };
    items.push(syn::Item::Verbatim(glue));
    quote!(#m).into()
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
/// `E0277` at the derive site. The error names the field type and the missing marker.
///
/// Each generic parameter receives a `Wysiwyg` bound. This is the heuristic of
/// `derive(Clone)`, and it over-constrains a parameter used in a `PhantomData` alone, as
/// `derive(Clone)` does. Write the impl by hand where that over-constraint is wrong.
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
    // derive(Clone)'s heuristic: every type parameter is bound.
    let mut generics = ast.generics.clone();
    generics
        .type_params_mut()
        .for_each(|t| t.bounds.push(parse_quote!(#AC::base::Wysiwyg)));
    let (impl_g, ty_g, where_c) = generics.split_for_impl();
    Ok(quote! {
        #[automatically_derived]
        impl #impl_g #AC::base::Wysiwyg for #name #ty_g #where_c {}
        const _: () = {
            // Type-checked, never called: each line is the per-field
            // structural obligation, failing loudly (E0277) if unmet.
            #[allow(dead_code, non_snake_case)]
            // The parameter brings the type's implied bounds (`T: 'a` for `&'a [T]`).
            fn __machines_wysiwyg_field_check #impl_g (_: &#name #ty_g) #where_c {
                fn __assert<__T: #AC::base::Wysiwyg>() {}
                #( __assert::<#field_tys>(); )*
            }
        };
    })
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
/// The derive rejects a struct, a union, a generic enum, and any variant with fields. A
/// variant with a finite field is finite too, and this derive does not count it. Write the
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
