//! Proof assistance for receiver-selected contracts, with no heap or OS calls
//! in the checker. No submitted byte sequence is loaded as code.
#![no_std]
#![forbid(unsafe_code)]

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
