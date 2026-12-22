//! A host can release the allocation that held a superseded policy.
//! The checker owns a strong reference to exactly the bytes whose prefix
//! it records. No borrowed verdict is made static or imported by a key.
use super::{ChangeError, Checked, Failure, History, Progress, Request};
use crate::fold::{stream::SharedData, SharedCode};
use alloc::sync::Arc;

/// An owned, replay-checked prefix. Views are internal and temporary.
/// This type carries no permission to publish an update or execute code.
pub struct Journal {
    table: Arc<[u8]>,
    accepted: Progress,
    seen: [[u64; 4]; 256],
}

impl core::fmt::Debug for Journal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Journal")
            .field("accepted", &self.accepted)
            .finish_non_exhaustive()
    }
}

impl Journal {
    fn empty(table: &Arc<[u8]>) -> Self {
        Self {
            table: Arc::clone(table),
            accepted: Progress::default(),
            seen: [[0; 4]; 256],
        }
    }
    pub fn from_code(source: &SharedCode) -> Self {
        Self::empty(source.policy())
    }
    pub fn from_data(source: &SharedData) -> Self {
        Self::empty(source.policy())
    }
    pub fn offset(&self) -> u64 {
        self.accepted.offset
    }
    pub fn events(&self) -> u64 {
        self.accepted.events
    }
    pub fn state(&self) -> u8 {
        self.accepted.state
    }

    // Reconstruct only from this object's private, inseparable fields. The
    // parse cost depends on the number of policy runs, even for empty input.
    fn history(&self) -> Result<History<'_>, Failure> {
        let mut state = History::empty(&self.table)?;
        state.stream.reports.accepted = self.accepted;
        state.seen = self.seen;
        Ok(state)
    }

    pub fn check(
        &mut self,
        code: &Checked<'_>,
        at: u64,
        input: &[u8],
        report: impl FnOnce(Request<'_>) -> Option<u64>,
    ) -> Result<(), Failure> {
        let mut temp = self.history()?;
        temp.check(code, at, input, report)?;
        (self.accepted, self.seen) = (temp.stream.reports.accepted, temp.seen);
        Ok(())
    }

    pub fn check_data(&mut self, data: &SharedData, at: u64, input: &[u8]) -> Result<(), Failure> {
        let mut temp = self.history()?;
        temp.check_resident(&data.view(), at, input)?;
        (self.accepted, self.seen) = (temp.stream.reports.accepted, temp.seen);
        Ok(())
    }

    fn project(&self, dest: &Arc<[u8]>) -> Result<Self, ChangeError> {
        let next = self
            .history()
            .map_err(|_| ChangeError::InvalidModel)?
            .project(dest)?;
        Ok(Self {
            table: Arc::clone(dest),
            accepted: next.stream.reports.accepted,
            seen: next.seen,
        })
    }

    pub fn retarget_code(&self, dest: &SharedCode) -> Result<Self, ChangeError> {
        self.project(dest.policy())
    }
    pub fn retarget_data(&self, dest: &SharedData) -> Result<Self, ChangeError> {
        self.project(dest.policy())
    }
}
