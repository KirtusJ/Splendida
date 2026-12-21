//! Finite proof search over receiver-selected contracts. No heap or OS calls.
//! No input is loaded as code. Each profile defines its own proof rules.
#![no_std]
#![forbid(unsafe_code)]

pub mod sp01;
