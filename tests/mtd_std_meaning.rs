//! Under a std name, `collect` means what std's does: each case built both ways, compared.
//! std's side is built by `FromIterator::from_iter`, std's own trait.
#![no_implicit_prelude]
// std's side calls std's `FromIterator` and `Extend`, and builds std's collections. The
// lints reject these elsewhere. Here the comparison is the test, with a crossing to std at
// every line.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]

use ::machines::mtd::collections::{BTreeMap, HashMap};
use ::machines::mtd::fold::{FoldFrom, Sum};
use ::machines::mtd::prelude::*;
use ::std::iter::FromIterator as StdFromIterator;

type StdVec<T> = ::std::vec::Vec<T>;

#[test]
fn an_option_is_none_if_any_item_is() {
    let items = || vec![Some(String::from("a")), None, Some(String::from("b"))];
    let mtd: Option<String> = items().into_iter().collect();
    let std = <Option<String> as StdFromIterator<_>>::from_iter(items().into_std());
    assert_eq!((mtd.clone(), std), (None, None));
    let all: Option<Vec<u32>> = vec![Some(1u32), Some(2)].into_iter().collect();
    let std_all =
        <Option<StdVec<u32>> as StdFromIterator<_>>::from_iter(::std::vec![Some(1u32), Some(2)]);
    assert_eq!(all.map(|v| v.into_std()), std_all);
}

#[test]
fn a_result_is_the_first_error() {
    let items = || {
        vec![
            Ok(String::from("a")),
            Err(1u8),
            Ok(String::from("b")),
            Err(2),
        ]
    };
    let mtd: Result<String, u8> = items().into_iter().collect();
    let std = <Result<String, u8> as StdFromIterator<_>>::from_iter(items().into_std());
    assert_eq!((mtd, std), (Err(1), Err(1)));
}

#[test]
fn a_map_keeps_the_last_value() {
    let pairs = || {
        vec![
            ("a", String::from("x")),
            ("b", String::from("z")),
            ("a", String::from("y")),
        ]
    };
    let mtd: BTreeMap<&str, String> = pairs().into_iter().collect();
    let std = <::std::collections::BTreeMap<&str, String> as StdFromIterator<_>>::from_iter(
        pairs().into_std(),
    );
    assert_eq!(mtd.into_std(), std);
    let hashed: HashMap<&str, String> = pairs().into_iter().collect();
    let std_hashed = <::std::collections::HashMap<&str, String> as StdFromIterator<_>>::from_iter(
        pairs().into_std(),
    );
    assert_eq!(hashed.into_std(), std_hashed);
    let paths = || {
        vec![
            ("p", ::std::path::PathBuf::from("/a")),
            ("p", ::std::path::PathBuf::from("/b")),
        ]
    };
    let mtd_paths: BTreeMap<&str, ::std::path::PathBuf> = paths().into_iter().collect();
    let std_paths = <::std::collections::BTreeMap<&str, ::std::path::PathBuf> as StdFromIterator<
        _,
    >>::from_iter(paths().into_std());
    assert_eq!(mtd_paths.into_std(), std_paths);
}

#[test]
fn a_map_of_summaries_keeps_the_last_under_collect_and_merges_under_accumulate() {
    let sums = || vec![("a", Sum(1u32)), ("a", Sum(2))];
    let kept: BTreeMap<&str, Sum<u32>> = sums().into_iter().collect();
    let std = <::std::collections::BTreeMap<&str, Sum<u32>> as StdFromIterator<_>>::from_iter(
        sums().into_std(),
    );
    assert_eq!(kept.into_std(), std);
    let merged = FoldFrom(BTreeMap::<&str, Sum<u32>>::new()).fold(sums());
    assert_eq!(merged[&"a"], Sum(3));
    let merged_options = FoldFrom(None).fold(vec![Some(Sum(1u32)), None, Some(Sum(3))]);
    assert_eq!(merged_options, Some(Sum(4)));
}

#[test]
fn texts_and_pairs_join_as_std_does() {
    let mtd: String = vec!["ab", "c"].into_iter().collect();
    let std = <String as StdFromIterator<_>>::from_iter(::std::vec!["ab", "c"]);
    assert_eq!(mtd, std);
    let (n, c): (Vec<u8>, String) = vec![(1u8, 'x'), (2, 'y')].into_iter().collect();
    let (sn, sc) =
        <(StdVec<u8>, String) as StdFromIterator<_>>::from_iter(::std::vec![(1u8, 'x'), (2, 'y')]);
    assert_eq!((n.into_std(), c), (sn, sc));
}

#[test]
fn sets_heaps_and_queues_are_built_as_std_builds_them() {
    let set: ::machines::mtd::collections::BTreeSet<u8> = vec![3u8, 1, 3].into_iter().collect();
    let std_set =
        <::std::collections::BTreeSet<u8> as StdFromIterator<_>>::from_iter(::std::vec![3u8, 1, 3]);
    assert_eq!(set.into_std(), std_set);
    let heap: ::machines::mtd::collections::BinaryHeap<u8> = vec![2u8, 9, 4].into_iter().collect();
    let std_heap =
        <::std::collections::BinaryHeap<u8> as StdFromIterator<_>>::from_iter(::std::vec![
            2u8, 9, 4
        ]);
    assert_eq!(
        heap.into_std().into_sorted_vec(),
        std_heap.into_sorted_vec()
    );
    let queue: ::machines::mtd::collections::VecDeque<u8> = vec![1u8, 2].into_iter().collect();
    let std_queue =
        <::std::collections::VecDeque<u8> as StdFromIterator<_>>::from_iter(::std::vec![1u8, 2]);
    assert_eq!(queue.into_std(), std_queue);
}

#[test]
fn a_fold_in_means_what_std_s_extend_does() {
    let mut set = ::machines::mtd::collections::HashSet::from([1u8]);
    let _ = vec![1u8, 2].into_iter().fold(&mut set);
    let mut std_set = ::std::collections::HashSet::from([1u8]);
    ::std::iter::Extend::extend(&mut std_set, ::std::vec![1u8, 2]);
    assert_eq!(set.into_std(), std_set);
    let mut map = BTreeMap::from([("a", 1u8)]);
    let _ = vec![("a", 2u8)].into_iter().fold(map.overwrites());
    let mut std_map = ::std::collections::BTreeMap::from([("a", 1u8)]);
    ::std::iter::Extend::extend(&mut std_map, ::std::vec![("a", 2u8)]);
    assert_eq!(map.into_std(), std_map);
    let mut text = String::from("ab");
    let _ = "c d".split(' ').fold(&mut text);
    assert_eq!(text, "abcd");
}

#[test]
fn texts_of_every_kind() {
    let boxed: Box<str> = vec![Box::<str>::from("a"), Box::from("b")]
        .into_iter()
        .collect();
    let std_boxed = <Box<str> as StdFromIterator<_>>::from_iter(::std::vec![
        Box::<str>::from("a"),
        Box::from("b")
    ]);
    assert_eq!(boxed, std_boxed);
    let cow: ::std::borrow::Cow<'_, str> = "x y".split(' ').collect();
    assert_eq!(cow, "xy");
    let os: ::std::ffi::OsString = vec![::std::ffi::OsStr::new("a"), ::std::ffi::OsStr::new("b")]
        .into_iter()
        .collect();
    let std_os = <::std::ffi::OsString as StdFromIterator<_>>::from_iter(::std::vec![
        ::std::ffi::OsStr::new("a"),
        ::std::ffi::OsStr::new("b")
    ]);
    assert_eq!(os, std_os);
    // An absolute piece replaces what came before, as std's `push` does.
    let path: ::std::path::PathBuf = vec!["/a", "b", "/c"].into_iter().collect();
    let std_path =
        <::std::path::PathBuf as StdFromIterator<_>>::from_iter(::std::vec!["/a", "b", "/c"]);
    assert_eq!(
        (path.clone(), std_path),
        (::std::path::PathBuf::from("/c"), path)
    );
    let unit: Result<(), u8> = vec![Ok(()), Err(3u8), Err(4)].into_iter().collect();
    let std_unit =
        <Result<(), u8> as StdFromIterator<_>>::from_iter(::std::vec![Ok(()), Err(3u8), Err(4)]);
    assert_eq!((unit, std_unit), (Err(3), Err(3)));
}

#[test]
fn a_map_is_rebuilt_from_its_own_entries() {
    let m = HashMap::from([("a", 1u32), ("b", 2)]);
    let doubled: HashMap<&str, u32> = m.clone().into_iter().map_values(|v| v * 2).collect();
    assert_eq!((doubled[&"a"], doubled[&"b"]), (2, 4));
    let sorted: BTreeMap<&str, u32> = m.into_iter().collect();
    let keys: Vec<&str> = sorted.into_keys().collect();
    assert_eq!(keys, vec!["a", "b"]);
    let some: Option<::machines::mtd::collections::HashSet<u32>> =
        ::machines::mtd::collections::HashSet::from([1u32, 2])
            .into_iter()
            .map(Some)
            .collect();
    assert_eq!(some.map(|s| s.len()), Some(2));
}

/// std's side of the adapter tests: `0..len`, tripled, the evens kept, by std's own trait.
fn std_evens(len: u32) -> ::std::iter::Filter<::std::ops::Range<u32>, fn(&u32) -> bool> {
    ::std::iter::Iterator::filter(0..len, |x: &u32| (x * 3) % 2 == 0)
}
/// The same, on mtd's adapters over a `vec!`.
fn mtd_evens(
    len: u32,
) -> impl Iterator<Item = u32, Contract = ::machines::mtd::execution::Plain> + Clone {
    let v: Vec<u32> = (0..len).collect();
    v.into_iter().filter(|x| (x * 3) % 2 == 0)
}
fn std_tripled(len: u32) -> StdVec<u32> {
    ::std::iter::Iterator::collect(::std::iter::Iterator::map(std_evens(len), |x| x * 3))
}

#[test]
fn step_by_on_an_adapter_is_std_s() {
    let cases = (0..9u32).flat_map(|len| (1..5usize).map(move |step| (len, step)));
    assert!(cases.all(|(len, step)| {
        let mtd: Vec<u32> = mtd_evens(len).map(|x| x * 3).step_by(step).collect();
        let std: StdVec<u32> = ::std::iter::Iterator::collect(::std::iter::Iterator::step_by(
            ::std::iter::IntoIterator::into_iter(std_tripled(len)),
            step,
        ));
        mtd.into_std() == std
    }));
}

#[test]
fn cycle_on_an_adapter_is_std_s() {
    let cases = (0..6u32).flat_map(|len| (0..12usize).map(move |n| (len, n)));
    assert!(cases.all(|(len, n)| {
        let mtd: Vec<u32> = mtd_evens(len).map(|x| x * 3).cycle().take(n).collect();
        let std: StdVec<u32> = ::std::iter::Iterator::collect(::std::iter::Iterator::take(
            ::std::iter::Iterator::cycle(::std::iter::IntoIterator::into_iter(std_tripled(len))),
            n,
        ));
        mtd.into_std() == std
    }));
}

#[test]
fn an_adapter_stored_then_reversed_is_std_s_rev() {
    assert!((0..9u32).all(|len| {
        let stored: Vec<u32> = mtd_evens(len).map(|x| x * 3).collect();
        let mtd: Vec<u32> = stored.into_iter().rev().collect();
        let std: StdVec<u32> = ::std::iter::Iterator::collect(::std::iter::Iterator::rev(
            ::std::iter::IntoIterator::into_iter(std_tripled(len)),
        ));
        mtd.into_std() == std
    }));
    // A stream with no order: `sorted()` gives it one, then `rev()` reads from the largest.
    let ids = ::machines::mtd::collections::HashSet::from([3u32, 1, 2]);
    let largest_first: Vec<u32> = ids.into_iter().sorted().rev().collect();
    assert_eq!(largest_first, vec![3, 2, 1]);
}

#[test]
fn until_err_is_std_s_map_while_and_the_first_error() {
    let cases = || {
        vec![
            vec![Ok(1u32), Ok(2)],
            vec![Err('a'), Ok(1)],
            vec![Ok(1), Err('a'), Ok(2), Err('b')],
            vec![],
        ]
    };
    let mtd: Vec<(Vec<u32>, Result<(), char>)> = cases()
        .into_iter()
        .map(|case| {
            let mut oks = case.into_iter().until_err();
            let read: Vec<u32> = (&mut oks).collect();
            (read, oks.end())
        })
        .collect();
    let std: StdVec<(StdVec<u32>, Result<(), char>)> =
        ::std::iter::Iterator::collect(::std::iter::Iterator::map(
            ::std::iter::IntoIterator::into_iter(cases().into_std()),
            |case| {
                let case = case.into_std();
                let oks = ::std::iter::Iterator::collect(::std::iter::Iterator::map_while(
                    ::std::iter::IntoIterator::into_iter(case.clone()),
                    |r| r.ok(),
                ));
                let first = ::std::iter::Iterator::find_map(
                    &mut ::std::iter::IntoIterator::into_iter(case),
                    |r: Result<u32, char>| r.err(),
                );
                (oks, first.map_or(Ok(()), Err))
            },
        ));
    let mtd: StdVec<(StdVec<u32>, Result<(), char>)> = mtd
        .into_iter()
        .map(|(read, end)| (read.into_std(), end))
        .collect::<Vec<_>>()
        .into_std();
    assert_eq!(mtd, std);
}
