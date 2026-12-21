//! Check a finite inductive invariant for a receiver-supplied transition rule.
//!
//! A step inspects one abstract state. A local error is `Err(reason)`, never
//! `Ok(Next::Stop)`. Both branches of a fork are obligations. A state can
//! appear more than once. The state space itself need not be finite.
//!
//! The receiver must use stable equality and a fixed, total step function.
//! Equal states must agree on local success or failure and, on success,
//! have the same set of successor equality classes.
//!
//! For an explicit quotient, the receiver must also justify the abstraction:
//! the abstract start represents the concrete start. Whenever an abstract
//! state represents a concrete state and its step succeeds, the concrete
//! step must succeed and every concrete successor must be represented by
//! some abstract successor. Extra abstract successors are allowed.
//! Rust's `Eq` and `Fn` bounds alone cannot establish these obligations.
//! The receiver's rule is trusted code. A candidate is a list of data.
//!
//! ```
//! use splendida::invariant::{check, explore, Next};
//! // Start at zero. At one, either return to zero or stop at two.
//! let step = |s| match s {
//!     0 => Ok(Next::One(1)),
//!     1 => Ok(Next::Both(0, 2)),
//!     2 => Ok(Next::Stop),
//!     _ => Err("outside"),
//! };
//! let mut buffer = [0; 3];
//! let states = explore(0, &mut buffer, step).unwrap();
//! assert_eq!(states, [0, 1, 2]);
//! assert_eq!(check(0, states, step), Ok(()));
//! assert!(check(0, &[0, 1], step).is_err());
//! ```

/// Local success with zero, one or two possible next states.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Next<S> {
    Stop,
    One(S),
    Both(S, S),
}

/// A counterexample to the supplied invariant, possibly at an unreachable state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rejection<S, E> {
    MissingStart,
    Local { at: S, reason: E },
    MissingEdge { from: S, to: S },
}

/// Check the receiver's rule directly, without using any search results other
/// than the list of states. Acceptance concerns all finite prefixes. A cycle
/// can pass. It makes no promise of termination or a useful result.
///
/// For n entries, at most n step calls and 2n+1 linear membership tests.
/// No recursion, scratch space or allocation in this function.
pub fn check<S: Copy + Eq, E>(
    start: S,
    invariant: &[S],
    step: impl Fn(S) -> Result<Next<S>, E>,
) -> Result<(), Rejection<S, E>> {
    if !invariant.contains(&start) {
        return Err(Rejection::MissingStart);
    }
    for &at in invariant {
        let require = |to| {
            if invariant.contains(&to) {
                Ok(())
            } else {
                Err(Rejection::MissingEdge { from: at, to })
            }
        };
        match step(at).map_err(|reason| Rejection::Local { at, reason })? {
            Next::Stop => {}
            Next::One(to) => require(to)?,
            Next::Both(a, b) => {
                require(a)?;
                require(b)?;
            }
        }
    }
    Ok(())
}

/// Search stopped before it produced a candidate. No partial list is a proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SearchError<S, E> {
    Capacity,
    Local { at: S, reason: E },
}

/// Optional breadth-first search for a finite candidate. Space is supplied by
/// the caller. Check the returned prefix with [`check`] against the intended
/// rule. On error the buffer may have changed and must not be used as evidence.
///
/// At most `space.len()` step calls and twice that many linear membership
/// tests. Exhausting space says nothing about subsequent safety or failure.
pub fn explore<S: Copy + Eq, E>(
    start: S,
    space: &mut [S],
    step: impl Fn(S) -> Result<Next<S>, E>,
) -> Result<&[S], SearchError<S, E>> {
    *space.first_mut().ok_or(SearchError::Capacity)? = start;
    let mut count = 1;
    let mut cursor = 0;
    while cursor < count {
        let at = space[cursor];
        cursor += 1;
        let candidates = match step(at).map_err(|reason| SearchError::Local { at, reason })? {
            Next::Stop => continue,
            Next::One(to) => [Some(to), None],
            Next::Both(a, b) => [Some(a), Some(b)],
        };
        for to in candidates.into_iter().flatten() {
            if !space[..count].contains(&to) {
                *space.get_mut(count).ok_or(SearchError::Capacity)? = to;
                count += 1;
            }
        }
    }
    Ok(&space[..count])
}
