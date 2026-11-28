//! Operational boundaries for inert processes. The custodian owns the public-key
//! registry, clock, live-state observations and reserve. These are trust inputs.
pub mod contract;
pub mod custody;
pub mod escrow;
pub mod grants;
