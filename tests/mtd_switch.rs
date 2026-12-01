//! Code written against `machines::mtd` as a replacement for std: no implicit prelude, `machines::mtd::prelude`.
#![no_implicit_prelude]

use ::machines::mtd::collections::{BTreeMap, BinaryHeap, HashMap, HashSet};
use ::machines::mtd::execution::{ByHand, Plain};
use ::machines::mtd::fold::{
    count, last, max, min, product, reduce, sum, FoldFrom, Last, Max, Min, Sum,
};
use ::machines::mtd::prelude::*;

#[test]
fn word_frequencies() {
    let text = "a rose is a rose is a rose";
    let counts =
        FoldFrom(HashMap::<&str, Sum<u32>>::new()).fold(text.split_whitespace().map(|w| (w, 1)));
    assert_eq!(
        (counts[&"rose"], counts[&"is"], counts.len()),
        (Sum(3), Sum(2), 3)
    );
    let sorted = FoldFrom(BTreeMap::<&str, Sum<u32>>::new()).fold(text.split(' ').map(|w| (w, 1)));
    let words: Vec<&str> = sorted.into_keys().collect();
    assert_eq!(words, vec!["a", "is", "rose"]);
}

#[test]
fn a_text_is_read_in_order() {
    let letters: Vec<(usize, char)> = "héllo".chars().enumerate().collect();
    assert_eq!((letters.len(), letters[1]), (5, (1, 'é')));
    assert_eq!(
        last().fold_wrapped("a b c".split(' ').take(2)),
        Some(Last("b"))
    );
    assert_eq!('ß'.to_uppercase().first(), Some('S'));
    let words: Vec<&str> = "x y".split(' ').collect();
    assert_eq!(words, vec!["x", "y"]);
    let shout: String = "quiet".chars().map(|c| c.to_ascii_uppercase()).collect();
    assert_eq!(shout, "QUIET");
    let joined: Box<str> = "a-b".split('-').collect();
    assert_eq!(&*joined, "ab");
    let path: ::std::path::PathBuf = ::machines::mtd::path::Path::new("/usr/lib")
        .components()
        .collect();
    assert_eq!(path, ::machines::mtd::path::Path::new("/usr/lib"));
    let longest =
        reduce::<Max<usize>>().fold_wrapped("to be or not".split(' ').map(|w| Max(w.len())));
    assert_eq!(longest, Some(Max(3)));
    assert_eq!(
        max().fold_wrapped("to be or not".split(' ').map(str::len)),
        Some(Max(3))
    );
    let backwards: String = "abc".chars().rev().collect();
    assert_eq!(backwards, "cba");
}

#[test]
fn std_names_with_their_meanings() {
    let t = "a b c";
    assert_eq!(t.split(' ').skip(1).first(), Some("b"));
    assert_eq!(
        last().fold_wrapped(t.split(' ').step_by(2)),
        Some(Last("c"))
    );
    assert!((0..3).any(|x| x == 1) && (0..3).all(|x| x < 3));
    assert_eq!(t.chars().position(|c| c == 'b'), Some(2));
    assert_eq!(t.chars().find(|c| *c != 'a'), Some(' '));
    let mut letters = 'a'..='e';
    assert_eq!(letters.nth(1), Some('b'));
    assert_eq!(letters.first(), Some('c'));
    let looped: Vec<u8> = Some(7u8).into_iter().cycle().take(3).collect();
    assert_eq!(looped, vec![7, 7, 7]);
}

#[test]
fn folds_are_machines() {
    let t = "a b c";
    assert_eq!(count().fold(t.split(' ')), 3);
    assert_eq!(
        (sum().fold(0u32..4), product().fold(1u32..4)),
        (Sum(6), ::machines::mtd::fold::Product(6))
    );
    assert_eq!(min().fold_wrapped(0u8..3), Some(Min(0)));
    assert_eq!(
        sum().fold(t.chars().filter_map(|c| c.to_digit(16))),
        Sum(10 + 11 + 12)
    );
    let seen = FoldFrom(String::new()).fold(t.split(' '));
    assert_eq!(seen, "abc");
    // One pass, two answers: machines compose where methods cannot.
    let mean = ::machines::mtd::machines::Pair(count(), sum())
        .map_footnote(|(n, Sum(total))| total / n as u32);
    assert_eq!(mean.fold_wrapped(1u32..=5), Some(3));
    // The crate's totals saturate (or check), in every order.
    assert_eq!(sum().fold(vec![u8::MAX, 1]), Sum(u8::MAX));
    let secs = |s| ::machines::mtd::time::Duration::from_secs(s);
    assert_eq!(sum().fold(vec![secs(1), secs(2)]), Sum(secs(3)));
    let wrapped = ::machines::mtd::collections::HashSet::from([
        ::machines::mtd::num::Wrapping(200u8),
        ::machines::mtd::num::Wrapping(100),
    ]);
    assert_eq!(
        (
            sum().fold(wrapped.clone()).0 .0,
            product().fold(wrapped).0 .0
        ),
        (44, 32)
    );
}

#[test]
fn values_of_one_slot_and_ranges() {
    let squares: Vec<u32> = (1u32..=4).map(|n| n * n).collect();
    assert_eq!(squares, vec![1, 4, 9, 16]);
    assert_eq!(squares.first(), Some(&1));
    let pairs: Vec<(u8, char)> = (0u8..).zip('a'..='c').collect();
    assert_eq!(pairs, vec![(0, 'a'), (1, 'b'), (2, 'c')]);
    let some: Vec<u8, Plain> = Some(7u8).into_iter().chain(None).collect();
    assert_eq!(some, vec![7]);
    let first_three: Vec<u64> = (10u64..).take(3).collect();
    assert_eq!(first_three, vec![10, 11, 12]);
}

#[test]
fn results_stop_at_the_first_error() {
    let total: Result<Vec<u32>, ::std::string::String> = "4 5 six 7"
        .split(' ')
        .map(|w| w.parse::<u32>().map_err(|_| String::from(w)))
        .collect();
    assert_eq!(total, Err(String::from("six")));
    let fine: Result<Vec<u32>, ()> = (1u32..4).map(Ok).collect();
    assert_eq!(fine.map(|v| sum().fold(v)), Ok(Sum(6)));
}

/// `until_err` is one method under the prelude, for a stream and for a machine: no E0034.
#[test]
fn until_err_on_a_stream_and_on_a_machine() {
    let parsed = || {
        "4 5 six 7"
            .split(' ')
            .map(|w| w.parse::<u32>().map_err(|_| w))
    };
    let mut oks = parsed().until_err();
    let read: Vec<u32> = (&mut oks).collect();
    assert_eq!((read, oks.end()), (vec![4, 5], Err("six")));
    assert_eq!(sum::<u32>().until_err().fold(parsed()), Err("six"));
    assert_eq!(count().until_err().fold(parsed().take(2)), Ok(2));
}

#[test]
fn unzip_and_bags() {
    let (names, ages): (Vec<&str>, Vec<u32>) = vec![("ann", 3u32), ("bo", 4)].into_iter().collect();
    assert_eq!((names, sum().fold(ages)), (vec!["ann", "bo"], Sum(7)));
    let mut heap: BinaryHeap<u8> = HashSet::from([5u8, 1, 8]).into_iter().collect();
    assert_eq!(heap.pop(), Some(8));
    let rest = heap.into_sorted_vec();
    assert_eq!((rest.len(), rest.first()), (2, Some(&1)));
}

#[test]
fn a_list_written_by_hand_claims_nothing_until_sorted() {
    let mut v: Vec<u32, ByHand> = Vec::new();
    v.push(3);
    v.push(1);
    v.push(2);
    // A list written by hand has no end and no positions: `retain` takes an item out.
    v.retain(|x| *x != 1);
    assert!(!v.contains(&1));
    let from_std: Vec<u32, ByHand> = Vec::from(::std::vec![9u32]);
    // std's `extend`: a fold into the list.
    let _ = Some(5u32).into_iter().fold(&mut v);
    let _ = (&from_std).into_iter().fold(&mut v);
    let rev: Vec<u32> = vec![1u32, 2].into_iter().rev().collect();
    assert_eq!(rev, vec![2, 1]);
    let copied: Vec<u32> = vec![1u32, 2].iter().copied().collect();
    assert_eq!(copied, vec![1, 2]);
    assert_eq!(vec!["a", "b"].join("-"), "a-b");
    let list = vec![1u32, 2, 3];
    assert_eq!((&list[1..], list.as_slice().len()), (&[2u32, 3][..], 3));
    let windows: Vec<&[u32]> = list.windows(2).collect();
    assert_eq!(windows, vec![&[1u32, 2][..], &[2, 3][..]]);
    let chunks = count().fold(list.chunks(2));
    assert_eq!(chunks, 2);
    let newest = list.into_iter().rev().first();
    assert_eq!(newest, Some(3));
    let pairs: Vec<(u8, char)> = ::machines::mtd::iter::zip(0u8..2, 'x'..='y').collect();
    assert_eq!(pairs, vec![(0, 'x'), (1, 'y')]);
    assert!(from_std.contains(&9));
    let sorted = v.sorted();
    assert_eq!((sorted.first(), sorted.last()), (Some(&2), Some(&9)));
}

#[test]
fn channels_count_without_an_order() {
    let (tx, rx) = ::machines::mtd::sync::mpsc::channel();
    let other = tx.clone();
    ::std::thread::spawn(move || other.send(1u8).unwrap())
        .join()
        .unwrap();
    tx.send(2).unwrap();
    drop(tx);
    let seen = Vec::from_stream(rx);
    assert_eq!((seen.len(), seen.contains(&1)), (2, true));
}

#[test]
fn a_borrow_reads_what_is_left() {
    let mut numbers = 1u32..=5;
    let head: Vec<u32> = (&mut numbers).take(2).collect();
    let rest = count().fold_wrapped(&mut numbers);
    assert_eq!((head, rest), (vec![1, 2], Some(3)));
    let more: Vec<u8> = vec![1u8].into_iter().chain(Some(2u8)).collect();
    assert_eq!(more, vec![1, 2]);
}

#[test]
fn every_std_path_is_here() {
    let _: ::machines::mtd::time::Duration = ::machines::mtd::time::Duration::from_secs(1);
    let _: ::machines::mtd::rc::Rc<u8> = ::machines::mtd::rc::Rc::new(1);
    let _: ::machines::mtd::num::NonZeroU8 = ::machines::mtd::num::NonZeroU8::MIN;
    let _: ::machines::mtd::collections::hash_map::RandomState = ::std::default::Default::default();
    let _: fn(u8) -> ::machines::mtd::iter::Once<u8> = ::machines::mtd::iter::once;
    let _ = ::machines::mtd::f64::consts::PI;
    let _ = ::machines::mtd::mem::size_of::<u8>();
    let mut m = HashMap::new();
    let entry: ::machines::mtd::collections::hash_map::Entry<'_, char, u8> = m.entry('a');
    *entry.or_insert(0) += 1;
    assert_eq!(m[&'a'], 1);
}

/// `#[derive(Finite)]`: variants numbered in declaration order, and the round trip.
#[cfg(feature = "derive")]
#[test]
fn a_fieldless_enum_is_finite() {
    use ::machines::mtd::base::Finite;
    #[derive(Clone, Copy, PartialEq, Eq, Debug, ::machines::Finite)]
    enum Mode {
        Start,
        Field,
        Quoted,
    }
    assert_eq!(Mode::N, 3);
    let all: Vec<Mode> = (0..Mode::N).map(Mode::from_index).collect();
    assert_eq!(all, vec![Mode::Start, Mode::Field, Mode::Quoted]);
    assert!(all.iter().all(|m| Mode::from_index(m.index()) == *m));
}

/// A list compares with an array by position, and an empty map needs no `Default` of its
/// keys or values.
#[test]
fn a_list_equals_an_array_and_an_empty_map_is_default() {
    struct Key(u8);
    impl ::machines::mtd::cmp::PartialEq for Key {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }
    impl ::machines::mtd::cmp::Eq for Key {}
    impl ::machines::mtd::cmp::PartialOrd for Key {
        fn partial_cmp(&self, other: &Self) -> Option<::machines::mtd::cmp::Ordering> {
            Some(self.cmp(other))
        }
    }
    impl ::machines::mtd::cmp::Ord for Key {
        fn cmp(&self, other: &Self) -> ::machines::mtd::cmp::Ordering {
            self.0.cmp(&other.0)
        }
    }
    // Claims: `Key` compares its one byte, so equal keys stay equal and the order is the
    // byte's on every run.
    impl ::machines::mtd::execution::StableEq for Key {}
    impl ::machines::mtd::execution::StableOrd for Key {}
    let list: Vec<u32> = vec![3, 1, 4];
    assert_eq!(list, [3, 1, 4]);
    // `Key` has no `Default`, so this compiles only if the map's `Default` needs none.
    let map: ::machines::mtd::collections::BTreeMap<Key, Key> = ::std::default::Default::default();
    assert!(map.is_empty());
}
