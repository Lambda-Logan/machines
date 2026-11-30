//! A small port of HXT (the Haskell XML Toolbox) — its arrow-based XML filters — over
//! [`machines::push_based`].
//!
//! HXT's core is the list arrow `newtype LA a b = LA (a -> [b])`: one input, many outputs,
//! composed by `concatMap`. Every XML filter (`getChildren`, `deep`, `hasName`, `getText`)
//! is an instance, and a query reads from left to right:
//! `getChildren >>> hasName "p" >>> getChildren >>> getText`.
//!
// ste-exception(10): "faucet" and "pumps" name the `Faucet` trait and its `pump_into` method; a paraphrase hides the API.
//! Here a filter applied to a node is a [`Faucet`] of borrowed nodes: it pumps what it
//! selects into whatever sink it is handed, and it stops where the sink stops. Composition
//! (`>>>`) pumps the second filter's selection of each node the first selects into the same
//! sink. The naive port is `Fn(A) -> Vec<B>`, and it clones every node. The push form
//! borrows instead, so it clones no node, it reads the document once, and a sink that stops
//! (`TakeFirst`, which takes the first item) ends every faucet above it.
//!
//! Every filter declares its contract. A node's children arrive once each, in document
//! order, and they end, so every filter here is a faucet with the contract [`Plain`]. A sink
//! that requires the document order (`TakeFirst`, a list) therefore takes them.
//!
//! A filter's answer is a list of nodes, where the order counts and a repeat counts: that is
//! the free monoid on nodes (`Square.list-corner`). `Plain` is the contract of exactly that
//! structure, and `concatMap` is the monoid's own multiplication, which is why composing two
//! filters needs no new law. Pushing into a sink gives the same answer as reading the same
//! items by pull (`PushFeed.through-is-pull`).
//!
//! What push cannot do: a predicate over the whole answer list, such as `[last()]`,
//! `[position()=n]`, a sort or a count, must buffer the list. Borrowed nodes buffer with no
//! clone here, because the sink keeps `&Node`. A callback that lends each node for one call
//! cannot buffer them.
//!
//! Prerequisites: the `push_based` module documentation, for `Faucet` and `Sink`.

// A document is std's `Vec` of nodes, and filters give std's `Vec`s of borrows: the
// example is written with std's prelude, and its contracts end at those `Vec`s.
#![allow(clippy::disallowed_types)]

use machines::execution::{Clauses, Plain, Satisfies};
use machines::fold::take_first;
use machines::machines::{BlackboxMachine, Machine};
use machines::push_based::{ended, Faucet, Sink, SinkEnds};
use core::ops::ControlFlow::{self, Break, Continue};

/// A minimal XML node.
#[derive(Debug)]
enum Node {
    Elem(String, Vec<Node>),
    Text(String),
}

/// A filter: for one node, the nodes it selects, pushed into a sink in document order.
trait Filter<'a>: Copy {
    /// Push what it selects from `n` into `sink`.
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K>;
}

/// A filter applied to a node: a faucet.
struct On<'a, F>(F, &'a Node);
impl<'a, F: Filter<'a>> Faucet for On<'a, F> {
    type Item = &'a Node;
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

/// Push each of `nodes` into the sink, until it stops.
fn each<'a, K: Sink<&'a Node, HeartBeat = ()>>(
    nodes: &'a [Node],
    mut sink: K,
) -> ControlFlow<K::Footnote, K> {
    // allow(loop): a faucet over a slice of children drives its sink.
    for c in nodes {
        let ((), next) = sink.consume(c)?;
        sink = next;
    }
    Continue(sink)
}

// ---- the leaf filters (HXT's ArrowXml vocabulary) ----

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

/// `deep (hasName t)`: the shallowest elements named `t`; it does not descend into a match
/// (HXT's `deep`, against `multi`, which keeps descending).
#[derive(Clone, Copy)]
struct Deep(Tag);
impl<'a> Filter<'a> for Deep {
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K> {
        match n {
            Node::Elem(t, _) if *t == self.0 .0 => Continue(sink.consume(n)?.1),
            Node::Elem(_, cs) => {
                let mut sink = sink;
                // allow(loop): a tree walk: each child's selection, in document order.
                for c in cs {
                    sink = self.select(c, sink)?;
                }
                Continue(sink)
            }
            Node::Text(_) => Continue(sink),
        }
    }
}

/// `f >>> g`: what `g` selects from each node `f` selects, in order, into one sink.
#[derive(Clone, Copy)]
struct Then<F, G>(F, G);
impl<'a, F: Filter<'a>, G: Filter<'a>> Filter<'a> for Then<F, G> {
    fn select<K: Sink<&'a Node, HeartBeat = ()>>(
        self,
        n: &'a Node,
        sink: K,
    ) -> ControlFlow<K::Footnote, K> {
        // The sink is threaded through `f`'s selection inside a blackbox machine, which
        // hands each node to `g` together with the sink.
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

/// The sink `f >>> g` hands to `f`: from each node it is given, `g` selects into `sink`.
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

/// The text of the text nodes among `nodes` (HXT's `getText`, at the end of a query).
fn texts(nodes: &[&Node]) -> Vec<String> {
    let mut out = Vec::new();
    let _ = each_text(nodes, &mut out);
    out
}
fn each_text(nodes: &[&Node], out: &mut Vec<String>) -> Option<()> {
    let (n, rest) = nodes.split_first()?;
    if let Node::Text(s) = n {
        out.push(s.clone());
    }
    each_text(rest, out)
}

/// Run a filter to completion and keep what it selects (HXT's `runLA`).
fn select_all<'a, F: Filter<'a>>(f: F, doc: &'a Node) -> Vec<&'a Node> {
    let mut out = Vec::new();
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

    // 1. The HXT query, left-to-right: getChildren >>> hasName "p" >>> getChildren.
    let direct = texts(&select_all(Then(Then(Children, Tag("p")), Children), &doc));
    println!("direct <p> text:  {direct:?}");
    assert_eq!(direct, ["a", "b"]); // the nested <p> is not a direct child

    // 2. deep: every <p> anywhere, then its children.
    let all = texts(&select_all(Then(Deep(Tag("p")), Children), &doc));
    println!("deep <p> text:    {all:?}");
    assert_eq!(all, ["a", "nested", "b"]);

    // 3. short-circuit: the first match only. `TakeFirst` stops at its first item, and every
    //    faucet above it stops with it.
    let first_node =
        ended(On(Then(Deep(Tag("p")), Children), &doc).pump_into(take_first().unstarted()));
    let first_text = first_node.and_then(|n| texts(&[n]).pop());
    println!("first (stops):    {first_text:?}");
    assert_eq!(first_text.as_deref(), Some("a"));

    // 4. [last()]: the whole list is needed, so it is buffered; the buffer holds borrows.
    let ps = select_all(Then(Children, Tag("p")), &doc);
    let last = ps.last().map(|p| texts(&select_all(Children, p)));
    println!("last <p> text:    {last:?}  (buffered, borrowed)");
    assert_eq!(last, Some(vec!["b".to_string()]));

    println!("\nHXT's list arrows as faucets: borrowed, single-pass, stopped by the sink.");
}
