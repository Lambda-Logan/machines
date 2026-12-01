//! A small port of the XML filters of HXT (the Haskell XML Toolbox), over
//! `machines::push_based`.
//!
//! The core of HXT is the list arrow `newtype LA a b = LA (a -> [b])`: one
//! input, many outputs, composed by `concatMap`. Every XML filter
//! (`getChildren`, `deep`, `hasName`, `getText`) is a list arrow, and a query
//! reads from left to right:
//! `getChildren >>> hasName "p" >>> getChildren >>> getText`.
//!
//! Here a filter applied to a node is a [`Faucet`] of borrowed nodes. Its
//! `pump_into` gives each node that it selects to the [`Sink`] it gets, in
//! document order, and it stops when the `Sink` stops. Composition (`>>>`)
//! gives each node that the first filter selects to the second filter,
//! together with that one `Sink`.
//!
//! The direct port is `Fn(&Node) -> Vec<&Node>`. Each step of a composition
//! then builds a list, and it builds all of the list before the next step
//! reads it. So a query that wants only the first node still selects every
//! node. The push form builds no list between two steps, and it borrows, so it
//! clones no node. `TakeFirst` is a `Sink` that takes the first item and
//! stops. When a `Sink` stops, every filter that gives to it stops too, and
//! the walk does not read the rest of the document.
//!
//! `On`, the filter applied to a node, declares one contract for every filter:
//! [`Plain`]. Each selected node arrives once, in document order, and the
//! selection ends. That is a claim (`HAZARDS.md`, boundary 2). It is true
//! because each filter visits each child once, in order, and a document is
//! finite. So a consumer that needs the document order (`TakeFirst`, a `Vec`)
//! takes the selection.
//!
//! A filter's answer is a list of nodes, in which the order and every repeat
//! count. `Square.list-corner` proves that the list contract tells apart
//! exactly the lists. That the lists are the free monoid on nodes is argued,
//! not proved. `Plain` is the contract of that structure, and `concatMap`
//! joins the lists with the monoid's own multiplication. That is why the
//! composition of two filters needs no new law.
//!
//! To push the items into a `Sink` gives the same answer as to read the same
//! items by pull (`PushFeed.Transducer.through-is-pull`). In the model, the
//! sink may refuse, as `TakeFirst` does, but the transducer's step never
//! stops. So the proof covers a filter that never stops by itself, and a
//! filter that does is argued, not proved.
//!
//! What push cannot do: a predicate over the whole answer list, such as
//! `[last()]`, `[position()=n]`, a sort or a count, must keep the list. Here
//! that copies no node, because the `Vec` keeps `&Node`. A callback that lends
//! each node for one call only cannot keep them.
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. The attribute removes
//! std's prelude. The import puts std's prelude back, with this crate's
//! `Iterator` and `Vec` in place of std's. `docs/mtd.md` explains them.
//!
//! Run it with `cargo run --example xml_filters`.
//!
//! Prerequisites: `filter_a_log.rs`, and the `push_based` module
//! documentation for `Faucet` and `Sink`.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::execution::{Clauses, Plain, Satisfies};
use ::machines::mtd::fold::take_first;
use ::machines::mtd::machines::BlackboxMachine;
use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
use ::machines::mtd::push_based::{ended, Faucet, Sink, SinkEnds};

/// A minimal XML node. The children are a `Vec` with the list contract: each
/// child once, in document order.
enum Node {
    Elem(String, Vec<Node>),
    Text(String),
}

/// A filter: for one node, the nodes it selects, given to a `Sink` in document
/// order.
trait Filter<'a>: Copy {
    /// Give what it selects from `n` to `sink`.
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K>;
}

/// A filter applied to a node: a `Faucet`.
struct On<'a, F>(F, &'a Node);
impl<'a, F: Filter<'a>> Faucet for On<'a, F> {
    type Item = &'a Node;
    // The claim, for every filter: each node once, in document order, and the
    // selection ends (`HAZARDS.md`, boundary 2).
    type Contract = Plain;
    fn pump_into<K, Need>(self, sink: K) -> ControlFlow<K::Footnote, K>
    where
        K: Sink<&'a Node, HeartBeat = (), Contract = Need>,
        Need: Clauses,
        Plain: Satisfies<Need> + Satisfies<SinkEnds>,
    {
        self.0.select(self.1, sink)
    }
}

/// Give each of `nodes` to the `Sink`, until it stops.
fn each<'a, K: Sink<&'a Node, HeartBeat = ()>>(
    nodes: &'a Vec<Node>,
    mut sink: K,
) -> ControlFlow<K::Footnote, K> {
    // allow(loop): a `Faucet` written by hand gives each child to its `Sink`.
    // The `Sink` has no contract bound here, so a crate source cannot give to
    // it; `On` checks the contract once, for the whole query.
    for c in nodes.as_slice() {
        let ((), next) = sink.consume(c)?;
        sink = next;
    }
    Continue(sink)
}

// ---- the leaf filters (the `ArrowXml` vocabulary of HXT) ----

/// `getChildren`: each child of an element (nothing for text).
#[derive(Clone, Copy)]
struct Children;
impl<'a> Filter<'a> for Children {
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K> {
        match n {
            Node::Elem(_, cs) => each(cs, sink),
            Node::Text(_) => Continue(sink),
        }
    }
}

/// `hasName t`: the node itself if it is an element named `t` (0 or 1 output).
#[derive(Clone, Copy)]
struct Tag(&'static str);
impl<'a> Filter<'a> for Tag {
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K> {
        match n {
            Node::Elem(t, _) if *t == self.0 => Continue(sink.consume(n)?.1),
            _ => Continue(sink),
        }
    }
}

/// `deep (hasName t)`: the shallowest elements named `t`. It does not go
/// down into a match. (That is `deep` in HXT. `multi` goes on down.)
#[derive(Clone, Copy)]
struct Deep(Tag);
impl<'a> Filter<'a> for Deep {
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K> {
        // HXT defines `deep f = f `orElse` (getChildren >>> deep f)`, and so
        // does this: a match, or else the same filter on each child. The
        // recursion is a composition, so it needs no loop. `Via` gives `self`
        // the `Sink` it got, so the type of the `Sink` does not grow with the
        // depth.
        match n {
            Node::Elem(t, _) if *t == self.0 .0 => Continue(sink.consume(n)?.1),
            _ => Then(Children, self).select(n, sink),
        }
    }
}

/// `f >>> g`: what `g` selects from each node that `f` selects, in order, into
/// one `Sink`.
#[derive(Clone, Copy)]
struct Then<F, G>(F, G);
impl<'a, F: Filter<'a>, G: Filter<'a>> Filter<'a> for Then<F, G> {
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K> {
        // `f` gets a blackbox machine that holds the `Sink`. The machine gives
        // each node from `f` to `g`, together with the `Sink`.
        let via = Via {
            g: self.1,
            sink: Some(sink),
            stopped: None,
        };
        match self.0.select(n, via) {
            Break(flow)
            | Continue(Via {
                stopped: Some(flow),
                ..
            }) => flow,
            Continue(via) => via.end(),
        }
    }
}

/// The `Sink` that `f >>> g` gives to `f`: from each node it gets, `g` selects
/// into `sink`.
struct Via<G, K, F> {
    g: G,
    sink: Option<K>,
    stopped: Option<ControlFlow<F, K>>,
}
impl<'a, G: Filter<'a>, K: Sink<&'a Node, HeartBeat = ()>> BlackboxMachine<&'a Node>
    for Via<G, K, K::Footnote>
{
    type Yields = ();
    type Footnote = ControlFlow<K::Footnote, K>;
    // `Via` needs what the `Sink` it holds needs: it gives that `Sink` what
    // `g` selects, in the order `f` gives the nodes (`HAZARDS.md`, boundary 4).
    type Contract = K::Contract;
    fn step(&mut self, m: &'a Node) -> ControlFlow<(), ()> {
        let Some(sink) = self.sink.take() else {
            return Break(());
        };
        match self.g.select(m, sink) {
            Continue(sink) => {
                self.sink = Some(sink);
                Continue(())
            }
            Break(footnote) => {
                self.stopped = Some(Break(footnote));
                Break(())
            }
        }
    }
    fn end(self) -> ControlFlow<K::Footnote, K> {
        match (self.stopped, self.sink) {
            (Some(flow), _) => flow,
            (None, Some(sink)) => Continue(sink),
            (None, None) => unreachable!("the sink is held until it stops"),
        }
    }
    fn end_boxed(self: Box<Self>) -> ControlFlow<K::Footnote, K> {
        (*self).end()
    }
}

/// The text of the text nodes among `nodes` (`getText` of HXT, at the end of a
/// query).
fn texts(nodes: Vec<&Node>) -> Vec<String> {
    nodes
        .into_iter()
        .filter_map(|n: &Node| match n {
            Node::Text(s) => Some(s.clone()),
            Node::Elem(..) => None,
        })
        .collect()
}

/// Run a filter to its end and keep what it selects (`runLA` of HXT).
fn select_all<'a, F: Filter<'a>>(f: F, doc: &'a Node) -> Vec<&'a Node> {
    let mut out = Vec::new();
    // A `Vec` takes every item and never stops, so the result is always
    // `Continue`, and the items are in `out`.
    let _ = On(f, doc).pump_into(&mut out);
    out
}

fn main() {
    // <div><p>a</p><span><p>nested</p></span><p>b</p></div>
    let doc = Node::Elem(
        "div".into(),
        vec![
            Node::Elem("p".into(), vec![Node::Text("a".into())]),
            Node::Elem(
                "span".into(),
                vec![Node::Elem("p".into(), vec![Node::Text("nested".into())])],
            ),
            Node::Elem("p".into(), vec![Node::Text("b".into())]),
        ],
    );

    // 1. The HXT query, from left to right:
    //    getChildren >>> hasName "p" >>> getChildren.
    let direct = texts(select_all(Then(Then(Children, Tag("p")), Children), &doc));
    println!("direct <p> text:  {direct:?}");
    // The nested <p> is not a direct child.
    assert_eq!(direct.as_slice(), ["a", "b"]);

    // 2. deep: every <p> at any depth, then its children.
    let all = texts(select_all(Then(Deep(Tag("p")), Children), &doc));
    println!("deep <p> text:    {all:?}");
    assert_eq!(all.as_slice(), ["a", "nested", "b"]);

    // 3. Stop early: the first match only. `TakeFirst` stops at its first
    //    item, and every filter that gives to it stops with it.
    let first_node =
        ended(On(Then(Deep(Tag("p")), Children), &doc).pump_into(take_first().unstarted()));
    let first_text = first_node.map(|n: &Node| texts(vec![n]));
    println!("first (stops):    {first_text:?}");
    assert_eq!(first_text, Some(vec!["a".to_string()]));

    // 4. [last()]: this needs the whole list, so the list is kept. It keeps
    //    borrows, and no node is copied.
    let ps = select_all(Then(Children, Tag("p")), &doc);
    let last = ps.last().map(|p: &&Node| texts(select_all(Children, p)));
    println!("last <p> text:    {last:?}  (kept, borrowed)");
    assert_eq!(last, Some(vec!["b".to_string()]));

    println!("\nThe list arrows of HXT as `Faucet`s: borrowed, one pass, stopped by the `Sink`.");
}
