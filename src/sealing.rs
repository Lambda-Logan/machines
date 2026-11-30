//! Limits who calls [`Iterator::next`](crate::iter::Iterator::next), so that a read of an
//! item states what it requires of the stream.
//!
//! [`Sealed`] is the token that `next` requires, and only the crate makes one. An impl of
//! `Iterator` is given a token with each call of `next`, and it passes the token on to the
//! streams it reads. Code outside an impl reads items with methods that state what they
//! require. It may also make a claim, with `Sealed::unchecked(lawful_reasoning)`.

use core::marker::PhantomData as P;

/// What an [`Iterator`](crate::iter::Iterator) impl is given with each call of `next`, and
/// what it requires to call `next` on the stream it reads. Only the crate makes one, so only
/// the crate's methods and the code inside an impl call `next`. Elsewhere, methods that
/// state what they require read the items. `next` stays sealed for now: a public `next`
/// requires an order and leave to stop, and nothing states those at a bare call.
///
/// A token lives for one call: an impl cannot keep it in a field and hand it out later.
/// ```compile_fail
/// use machines::{execution::*, faucet_by_pull, iter::Iterator, sealing::Sealed};
/// struct Leak<'a>(Option<Sealed<'a>>);
/// faucet_by_pull! { ['a] Leak<'a> => u32, Plain; }
/// impl<'a> Iterator for Leak<'a> {
///     fn next(&mut self, s: Sealed) -> Option<u32> {
///         self.0 = Some(s); // error: the `Sealed` does not outlive the call
///         None
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Sealed<'a>(P<fn(&'a ()) -> &'a ()>);
impl Sealed<'_> {
    /// Makes a token. Only the crate calls this.
    pub(crate) const fn new() -> Self {
        Sealed(P)
    }
    /// Makes a `Sealed` outside an impl, for an exit to code the contracts do not see: a std
    /// `Iterator` impl that gives this stream to std, or a visitor that hands each item to a
    /// closure.
    /// ```
    /// use machines::{execution::*, iter::{declare, Iterator}, sealing::Sealed};
    /// let mut bag = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1], "a bag");
    /// let any = bag.next(Sealed::unchecked("Either arrival is a right answer here."));
    /// assert!(matches!(any, Some(3 | 1)));
    /// ```
    ///
    /// # Contract
    /// This is a claim, and the compiler cannot check it. `lawful_reasoning` records why a
    /// read of the arrivals as they come is right here, which the contract does not declare.
    /// One of two reasons holds. What the caller does with the items does not depend on what
    /// the contract leaves open. Or the items go to code that nothing checks anyway.
    pub fn unchecked(lawful_reasoning: &'static str) -> Self {
        crate::iter::claimed(lawful_reasoning);
        Sealed(P)
    }
}
