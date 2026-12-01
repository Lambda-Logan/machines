// Written against the `machines` crate with std's prelude, as the README is. Its `Vec` and
// sets are std's. Streams with contracts fill them, and the contract ends there.
#![allow(clippy::disallowed_types)]
// Short uses of the crate, compiled and run. `readme_block_contracts` repeats the README's
// "Quick start" block; the README's own blocks also run as doctests (`cargo test --doc`).

#[test]
fn snippet_pieces() {
    use machines::iter::{declare, Iterator};
    use machines::machines::{Compose, Map};

    // A closure is a machine; `then` composes. Two closures compose to nothing at run time.
    let status_class = Map(|status: u16| status / 100);
    let is_server_error = Map(|class: u16| class == 5);
    let classify = status_class.then(is_server_error);
    assert_eq!(core::mem::size_of_val(&classify), 0);

    let statuses = declare::<machines::execution::Plain, _>(
        [503u16, 404],
        "a literal array: each item once, in its written order, and it ends",
    );
    let flags: Vec<bool> = statuses.through(classify).collect();
    assert_eq!(flags, [true, false]);
}

#[test]
fn snippet_duplicate_to() {
    use machines::iter::{declare, Iterator};
    use machines::machines::{Map, Pair, These};

    // Both read every item, each its own copy.
    let p = Pair(Map(|s: String| s.len()), Map(|s: String| s.to_uppercase()));
    let words = declare::<machines::execution::Plain, _>(
        ["dia".to_string()],
        "the array holds one word, and an array gives each item once, in its written order, and it ends",
    );
    let both: Vec<These<usize, String>> = words.through(p).collect();
    assert_eq!(both, [These::Both(3, "DIA".to_string())]);
}

#[test]
fn snippet_result_pipelines() {
    use machines::fold::sum;
    use machines::iter::{declare, Iterator};
    use machines::machines::{Compose, Machine};

    // Per item, `Result`'s own methods; across items, stop at the first error.
    let parse = |s: &str| s.parse::<i64>().map_err(|_| "not a number");
    let positive = |n: i64| if n > 0 { Ok(n) } else { Err("not positive") };
    let checked = |s: &str| parse(s).and_then(positive);
    assert_eq!(
        (checked("42"), checked("-7"), checked("x")),
        (Ok(42), Err("not positive"), Err("not a number"))
    );

    let lines = || {
        declare::<machines::execution::Plain, _>(
            ["4", "2", "x", "-1"],
            "a literal array: each item once, in its written order, and it ends",
        )
    };
    assert_eq!(
        sum().until_err().fold_wrapped(lines().map(checked)),
        Some(Err("not a number"))
    );
    let fine = declare::<machines::execution::Plain, _>(
        ["4", "2"],
        "a literal array: each item once, in its written order, and it ends",
    );
    assert_eq!(
        sum().until_err().fold_wrapped(fine.map(checked)),
        Some(Ok(machines::fold::Sum(6)))
    );
}

#[test]
fn snippet_your_own_state() {
    use core::convert::Infallible;
    use machines::execution::*;
    use machines::iter::Iterator;
    use machines::machines::MutatedBy;

    /// How many bigrams are "ss".
    #[derive(Debug, PartialEq)]
    struct CountSs(u32);
    impl MutatedBy<&[u8]> for CountSs {
        type Contract = Needs<RepeatsMatter, AnyOrder, AnyEnding, AnyExit>;
        type Error = Infallible;
        fn try_eat(&mut self, bigram: &[u8]) -> Result<(), Infallible> {
            self.0 += u32::from(bigram == b"ss");
            Ok(())
        }
    }

    // A count of "ss" requires no order, and it requires each window once. A std
    // iterator declares nothing, so the claim records why each window arrives once.
    let windows = machines::iter::declare::<
        machines::execution::Provides<
            RepeatsMatter,
            AnyOrder,
            machines::execution::AlwaysEnds,
            machines::execution::CanExitEarly,
        >,
        _,
    >(
        b"mississippi".windows(2),
        "`windows` gives each two-byte window of the slice once, and the slice ends",
    );
    assert_eq!(windows.fold(CountSs(0)), CountSs(2));
}

#[test]
fn snippet_your_own_machine() {
    use core::ops::ControlFlow::{self, Break, Continue};
    use machines::execution::*;
    use machines::iter::declare;
    use machines::machines::{Keeps, Machine};

    /// Yields each item while the total stays inside the budget. Its footnote is the total.
    struct Budget(u32);
    impl Machine<u32, u32> for Budget {
        type State = u32;
        type Yields = u32;
        type InputContract = Needs<RepeatsMatter, ConsistentOrder, AnyEnding, CanExitEarly>;
        type YieldContract = Keeps;
        fn first_step(&self, t: u32) -> (u32, ControlFlow<(), u32>) {
            let mut spent = 0;
            let flow = self.next_step(&mut spent, t);
            (spent, flow)
        }
        fn next_step(&self, spent: &mut u32, t: u32) -> ControlFlow<(), u32> {
            if *spent + t > self.0 {
                return Break(());
            }
            *spent += t;
            Continue(t)
        }
        fn end(&self, spent: u32) -> u32 {
            spent
        }
    }

    let costs = declare::<machines::execution::Plain, _>(
        [4u32, 3, 5, 1],
        "a literal array: each item once, in its written order, and it ends",
    );
    assert_eq!(Budget(9).fold_wrapped(costs), Some(7));
}

#[test]
fn snippet_cps() {
    use core::ops::ControlFlow::{self, Continue};
    use machines::execution::*;
    use machines::push_based::{Faucet, Sink, SinkEnds};

    // A `Faucet` of one's own: the items of a slice, doubled, given to whatever `Sink` it
    // receives. It may read the sink's `HeartBeat`. This one does not, so it is a `Faucet`
    // for any `HeartBeat`.
    struct Doubled<'a>(&'a [u32]);
    impl<H> Faucet<H> for Doubled<'_> {
        type Item = u32;
        type Contract = Plain;
        fn pump_into<K, Need>(self, mut sink: K) -> ControlFlow<K::Footnote, K>
        where
            K: Sink<u32, HeartBeat = H, Contract = Need>,
            Need: Clauses,
            Plain: Satisfies<Need> + Satisfies<SinkEnds>,
        {
            // allow(loop): a `Faucet` gives items to its sink; this one reads a slice.
            for x in self.0 {
                let (_, next) = sink.consume(x * 2)?;
                sink = next;
            }
            Continue(sink)
        }
    }

    let mut out = Vec::new();
    assert!(Doubled(&[1, 2, 3]).pump_into(&mut out).is_continue());
    assert_eq!(out, [2, 4, 6]);
}

#[test]
fn snippet_functors() {
    use machines::data::{MapFn, MapOnce, Zip};

    fn double_all<T: MapFn<i32>>(t: T) -> T::Output<i32> {
        t.fmap(|x| x * 2)
    }
    assert_eq!(double_all(vec![1, 2]), vec![2, 4]);
    assert_eq!(double_all(Some(3)), Some(6));

    let owned = String::from("tag");
    assert_eq!(
        Some(1).fmap_once(move |n| format!("{owned}:{n}")),
        Some("tag:1".to_string())
    );

    let a: Result<i32, &str> = Ok(1);
    let b: Result<&str, &str> = Err("boom");
    assert_eq!(a.zip(b), Err("boom"));
}

#[test]
fn snippet_lens() {
    use machines::base::lens;

    struct Engine {
        rpm: u32,
    }
    struct Car {
        engine: Engine,
    }

    let rpm = lens(|c: &mut Car| &mut c.engine, |e: &mut Engine| &mut e.rpm);
    let mut car = Car {
        engine: Engine { rpm: 800 },
    };
    *rpm(&mut car) = 6000;
    assert_eq!(*rpm(&mut car), 6000);
}

// The fenced ```rust block of README.md's "Quick start", as printed there. The doctest of
// `README.md` runs the same block; this copy keeps it under `cargo test --test readme`.
// The `snippet_*` tests above and below cover the rest of the API.

#[test]
fn readme_block_contracts() {
    use machines::execution::*;
    use machines::fold::{sum, Sum};
    use machines::iter::{declare, Iterator};
    use machines::machines::Machine;
    use machines::scan::Running;

    // A stand-in for sensor readings: each sensor reports once, in no fixed order.
    // The claim declares less than the array gives, so the reason is true of the array.
    let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>(
        [3u32, 1, 4],
        "a literal array: each item once, and it ends; AnyOrder is weaker than its written order",
    );
    // A total does not depend on the order, so `sum` takes these readings.
    assert_eq!(sum().fold_wrapped(readings), Some(Sum(8)));
    // A running total depends on the order, so `Running` rejects these readings.

    // A stand-in for clock ticks, which arrive in a fixed order. An array carries `Plain`,
    // so it needs no claim.
    let ticks = machines::iter::IntoIterator::into_iter([3u32, 1, 4]);
    let running: Vec<Sum<u32>> = ticks.through(Running(sum())).collect();
    assert_eq!(running, [Sum(3), Sum(4), Sum(8)]);
}

#[test]
fn snippet_one_pass_two_answers() {
    use machines::iter::{from_std, Iterator};
    use std::collections::BTreeSet;

    let text = b"mississippi";
    let bigrams = from_std(text.windows(2)).map(|w: &[u8]| [w[0], w[1]]);
    let (all, distinct): (Vec<[u8; 2]>, BTreeSet<[u8; 2]>) =
        bigrams.fold((Vec::new(), BTreeSet::new()));
    assert_eq!((all.len(), distinct.len()), (10, 7));
}

#[test]
fn snippet_classify() {
    use machines::iter::{declare, Iterator};
    use machines::machines::{Compose, Map};

    let classify = Map(|status: u16| status / 100).then(Map(|class: u16| matches!(class, 4 | 5)));
    assert_eq!(core::mem::size_of_val(&classify), 0); // fused away
    let statuses = declare::<machines::execution::Plain, _>(
        [200u16, 404],
        "a literal array: each item once, in its written order, and it ends",
    );
    let flags: Vec<bool> = statuses.through(classify).collect();
    assert_eq!(flags, [false, true]);
}

#[cfg(feature = "derive")]
#[test]
fn snippet_cata() {
    use machines::cata::{pair, FoldAlg};
    use machines::Recursive;

    #[derive(Recursive)]
    enum Expr {
        Lit(i64),
        Add(Box<Expr>, Box<Expr>),
    }

    struct Eval;
    impl FoldAlg<Expr, ()> for Eval {
        type Out = i64;
        fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, i64>) -> i64
        where
            Expr: 'a,
        {
            match layer {
                ExprLayer::Lit(n) => *n,
                ExprLayer::Add(a, b) => a + b,
            }
        }
    }

    struct Depth;
    impl FoldAlg<Expr, ()> for Depth {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, usize>) -> usize
        where
            Expr: 'a,
        {
            match layer {
                ExprLayer::Lit(_) => 0,
                ExprLayer::Add(a, b) => a.max(b) + 1,
            }
        }
    }

    let e = Expr::Add(
        Box::new(Expr::Lit(2)),
        Box::new(Expr::Add(Box::new(Expr::Lit(3)), Box::new(Expr::Lit(4)))),
    );
    let (val, depth) = e.fold(&(), &pair(&Eval, &Depth));
    assert_eq!((val, depth), (9, 2));
}
