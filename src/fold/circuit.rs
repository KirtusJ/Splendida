//! Synchronous substitution of one-byte FT01 transitions. No code loading.
//! The caller fixes the original wires, observations and policy order.
//! A proposal may share or reorder nodes, never change a routed input.
use crate::packed::{derive, Layout};

pub const MAX_NODES: usize = 4096;
pub const MAX_REGISTERS: usize = 256;
pub const MAX_OUTPUTS: usize = 512;
pub const MAX_TABLES: usize = 64;
pub const CELLS: usize = 8 * 256;

// Slot 0 carries the unrestricted event. Slots 1..=8 are literals 0..=7.
// Registers follow. Each call appends a fresh (next, pulse) pair.
pub const FIRST_REGISTER: usize = 9;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Node {
    pub gate: u16,
    pub seed: u16,
    pub input: u16,
}

#[derive(Clone, Copy, Debug)]
pub struct Graph<'a> {
    pub registers: usize,
    pub calls: &'a [Node],
    /// First registers entries become the next state, in order.
    pub outputs: &'a [u16],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Bounds,
    Policy(usize),
    Data(usize),
    Reference(usize),
    Output(usize),
    Routing(usize),
    Observation(usize),
}

#[derive(Debug)]
pub struct Checked<'a> {
    graph: Graph<'a>,
    rows: &'a [[u8; CELLS]],
}
impl<'a> Checked<'a> {
    pub fn graph(&self) -> Graph<'a> {
        self.graph
    }
    pub fn rows(&self) -> &'a [[u8; CELLS]] {
        self.rows
    }
    pub fn scratch(&self) -> usize {
        FIRST_REGISTER + self.graph.registers + 2 * self.graph.calls.len()
    }
}

fn shape(g: Graph<'_>, tables: usize) -> Result<(), Error> {
    if g.registers > MAX_REGISTERS
        || g.calls.len() > MAX_NODES
        || g.outputs.len() > MAX_OUTPUTS
        || g.outputs.len() < g.registers
        || g.outputs.is_empty()
    {
        return Err(Error::Bounds);
    }
    let mut available = FIRST_REGISTER + g.registers;
    for (i, n) in g.calls.iter().enumerate() {
        if usize::from(n.gate) >= tables
            || n.seed == 0
            || usize::from(n.seed) >= available
            || usize::from(n.input) >= available
        {
            return Err(Error::Reference(i));
        }
        available += 2;
    }
    for (i, &v) in g.outputs.iter().enumerate() {
        if v == 0 || usize::from(v) >= available {
            return Err(Error::Output(i));
        }
    }
    Ok(())
}

/// Check both graphs, every derived P64 row, and a witness mapping each
/// original call to its implementation call. Output order is significant.
/// No claim about timing, hidden state, physical addresses, or a native ABI.
pub fn check<'a>(
    policies: &[&[u8]],
    source: Graph<'_>,
    proposal: Graph<'a>,
    rows: &'a [[u8; CELLS]],
    witness: &[u16],
) -> Result<Checked<'a>, Error> {
    if policies.is_empty()
        || policies.len() > MAX_TABLES
        || rows.len() != policies.len()
        || source.registers != proposal.registers
        || source.outputs.len() != proposal.outputs.len()
        || witness.len() != source.calls.len()
        || proposal.calls.len() > source.calls.len()
    {
        return Err(Error::Bounds);
    }
    shape(source, policies.len())?;
    shape(proposal, policies.len())?;
    let base = FIRST_REGISTER + source.registers;
    // Both references have already been range checked against their own prefixes.
    let route = |wire: u16| -> usize {
        let j = usize::from(wire);
        if j < base {
            j
        } else {
            let pair = j - base;
            base + 2 * usize::from(witness[pair / 2]) + pair % 2
        }
    };
    for (i, (&target, orig)) in witness.iter().zip(source.calls).enumerate() {
        let Some(new) = proposal.calls.get(usize::from(target)) else {
            return Err(Error::Routing(i));
        };
        if new.gate != orig.gate
            || usize::from(new.seed) != route(orig.seed)
            || usize::from(new.input) != route(orig.input)
        {
            return Err(Error::Routing(i));
        }
    }
    for (j, (&from, &to)) in source.outputs.iter().zip(proposal.outputs).enumerate() {
        if route(from) != usize::from(to) {
            return Err(Error::Observation(j));
        }
    }
    for (j, (&policy, table)) in policies.iter().zip(rows).enumerate() {
        if policy.get(4) != Some(&7) {
            return Err(Error::Policy(j));
        }
        let expected = derive(Layout::P64, policy).map_err(|_| Error::Policy(j))?;
        if expected.as_bytes() != table {
            return Err(Error::Data(j));
        }
    }
    Ok(Checked {
        graph: proposal,
        rows,
    })
}
