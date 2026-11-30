//! mtd without std: core's and alloc's paths, the crate's prelude, `vec!`, a fold and a
//! `BTreeMap`. It builds for `thumbv7em-none-eabi`, which has no std.
#![no_std]
#![no_implicit_prelude]
extern crate alloc;

use ::machines::mtd::collections::BTreeMap;
use ::machines::mtd::fold::{FoldFrom, Sum};
use ::machines::mtd::prelude::*;

/// The total of a basket's prices.
pub fn total() -> Sum<u32> {
    vec![3u32, 4, 5].into_iter().fold(Sum(0))
}

/// Each item's total, sorted by name.
pub fn by_name() -> BTreeMap<&'static str, Sum<u32>> {
    FoldFrom(BTreeMap::new()).fold(vec![("tea", Sum(3u32)), ("jam", Sum(4)), ("tea", Sum(5))])
}

/// The adapters and `array::from_fn`, without std: every other item of a cycle of the evens,
/// a table of squares, and the `Ok`s before the first `Err`.
pub fn adapters() -> (Vec<u32>, [usize; 4], Vec<u32>, Result<(), char>) {
    let evens: Vec<u32> = vec![1u32, 2, 3, 4]
        .into_iter()
        .filter(|x| x % 2 == 0)
        .collect();
    let stepped: Vec<u32> = evens.into_iter().cycle().take(5).step_by(2).collect();
    let squares: [usize; 4] = ::machines::mtd::array::from_fn(|i| i * i);
    let mut oks = vec![Ok(1u32), Ok(2), Err('x'), Ok(3)]
        .into_iter()
        .until_err();
    let read: Vec<u32> = (&mut oks).collect();
    (stepped, squares, read, oks.end())
}

/// alloc's prelude items, by their prelude names.
pub fn receipt() -> Box<String> {
    let total = total().0.to_string();
    Box::new(format!("{} items: {total}", by_name().len()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn folds_without_std() {
        assert_eq!(total(), Sum(12));
        assert_eq!(by_name()[&"tea"], Sum(8));
        assert_eq!(*receipt(), "2 items: 12".to_owned());
        assert_eq!(
            adapters(),
            (vec![2, 2, 2], [0, 1, 4, 9], vec![1, 2], Err('x'))
        );
    }
}
