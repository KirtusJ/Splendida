//! Independent dense reader for canonical FT01 policies. Only immutable
//! data is involved. No ABI, program, state map or callback is required.
use super::{Failure, History, Progress, Table};

/// Exact agreement of a borrowed dense table with the receiver's policy.
/// Cells are indexed by 256 * logical state + input byte. Bits 8..15
/// hold the logical successor, bit 0 is the event, and bits 1..7 are zero.
#[derive(Debug)]
pub struct Resident<'p> {
    table: &'p [u8],
    cells: &'p [u16],
}

/// Dense evidence backed by immutable buffers supplied by the host.
#[cfg(feature = "shared")]
#[derive(Debug)]
pub struct SharedData {
    table: alloc::sync::Arc<[u8]>,
    cells: alloc::sync::Arc<[u16]>,
}

#[cfg(feature = "shared")]
impl SharedData {
    pub fn check(
        table: alloc::sync::Arc<[u8]>,
        cells: alloc::sync::Arc<[u16]>,
    ) -> Result<Self, Failure> {
        Resident::check(&table, &cells)?;
        Ok(Self { table, cells })
    }
    pub fn view(&self) -> Resident<'_> {
        Resident {
            table: &self.table,
            cells: &self.cells,
        }
    }
    pub(super) fn policy(&self) -> &alloc::sync::Arc<[u8]> {
        &self.table
    }
}

impl<'p> Resident<'p> {
    /// Check every cell, including those in rows unreachable from reset.
    pub fn check(table: &'p [u8], cells: &'p [u16]) -> Result<Self, Failure> {
        let model = Table::parse(table).map_err(|_| Failure::InvalidModel)?;
        if cells.len() != model.states() * 256 {
            return Err(Failure::Length);
        }
        for (i, &cell) in cells.iter().enumerate() {
            if cell & 0xfe != 0 {
                return Err(Failure::ReservedBits);
            }
            if usize::from(cell >> 8) >= model.states() {
                return Err(Failure::UnknownState);
            }
            let edge = model
                .step((i / 256) as u8, i as u8)
                .ok_or(Failure::InvalidModel)?;
            let expected = (u16::from(edge.next) << 8) | u16::from(edge.event);
            if cell != expected {
                return Err(Failure::Disagreement);
            }
        }
        Ok(Self { table, cells })
    }

    pub fn table(&self) -> &'p [u8] {
        self.table
    }

    /// Stage a dense scan from a verified prefix. Only History's separate
    /// FT01 replay can commit this result and the corresponding edges.
    pub(super) fn stage(
        &self,
        history: &History<'_>,
        at: u64,
        input: &[u8],
    ) -> Result<Progress, Failure> {
        if !core::ptr::eq(history.table(), self.table) && history.table() != self.table {
            return Err(Failure::DifferentTable);
        }
        if history.offset() != at {
            return Err(Failure::Position);
        }
        let len = u32::try_from(input.len()).map_err(|_| Failure::Length)?;
        let offset = at.checked_add(u64::from(len)).ok_or(Failure::Length)?;
        let mut state = history.state();
        let mut count = 0u32;
        for &byte in input {
            let index = usize::from(state) * 256 + usize::from(byte);
            let &cell = self.cells.get(index).ok_or(Failure::InvalidModel)?;
            state = (cell >> 8) as u8;
            // At most one event per byte and the length fits u32.
            count += u32::from(cell & 1);
        }
        let events = history
            .events()
            .checked_add(u64::from(count))
            .ok_or(Failure::Length)?;
        Ok(Progress {
            offset,
            events,
            state,
        })
    }
}
