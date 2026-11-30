//! The seal on [`Iterator::next`](crate::iter::Iterator::next): [`Sealed`], which only the
//! crate makes. An impl of `Iterator` is given one with each call of `next` and passes it on
//! to the streams it reads; code outside an impl reads items with methods that state what
//! they need, or makes a claim with `Sealed::unchecked(lawful_reasoning)`.

use core::marker::PhantomData as P;

/// What an [`Iterator`](crate::iter::Iterator) impl is given with each call of `next`, and what it needs to call
/// `next` on the stream it reads. Only the crate makes one, so `next` is called only by the
/// crate's methods and from inside impls: elsewhere, items are read by methods that state
/// what they need. Sealed for now; a public `next` would need an order and leave to stop.
///
/// It lives for one call: an impl cannot keep it in a field and hand it out later.
/// ```compile_fail
/// use affine_cat::{execution::*, faucet_by_pull, iter::Iterator, sealing::Sealed};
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
    /// Only the crate makes one.
    pub(crate) const fn new() -> Self {
        Sealed(P)
    }
    /// A `Sealed` outside an impl: for an exit to code the contracts do not see, such as a
    /// std `Iterator` impl that gives this stream to std, or a visitor that hands each item
    /// to a closure.
    /// ```
    /// use affine_cat::{execution::*, iter::{declare, Iterator}, sealing::Sealed};
    /// let mut bag = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1], "a bag");
    /// let any = bag.next(Sealed::unchecked("Either arrival is a right answer here."));
    /// assert!(matches!(any, Some(3 | 1)));
    /// ```
    ///
    /// A claim: `lawful_reasoning` says why reading the arrivals as they come, which the
    /// contract does not promise, is right here: what is done with them does not depend on
    /// what the contract leaves open, or they go to code that is not checked anyway.
    pub fn unchecked(lawful_reasoning: &'static str) -> Self {
        crate::iter::claimed(lawful_reasoning);
        Sealed(P)
    }
}
