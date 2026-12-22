//! Proof assistance for receiver-selected contracts. The default checker
//! needs neither a heap nor an OS. The optional shared feature holds host
//! allocations. No submitted byte sequence is loaded as code.
#![no_std]
#![forbid(unsafe_code)]

#[cfg(feature = "shared")]
extern crate alloc;

pub mod cascade;
pub mod events;
pub mod fold;
pub mod grouped;
pub mod handoff;
pub mod invariant;
pub mod order;
pub mod packed;
pub mod sp01;
pub mod states;
pub mod threshold;
