//! Modified CAP Theorem & Grounded Futamura Host Towers:
//! - Confluent parallel ⊗ branch joins & irreversible ▸ stage seals (s < t).
//! - Minimal typed Chu ⊥ conflict cuts on incompatible mutations.
//! - Universe-stratified capabilities (Cap_k <= Cap_0) with Cap_net = ⊥ offline default.
//! - Linear handle conservation across both + completions and - faults.

use std::collections::BTreeMap;

use crate::ftn::{Chu, ChuRefutation, Stage};

/// Capability ceiling enforced across host rungs (Cap_k <= Cap_0).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Capabilities {
    pub allow_stdio: bool,
    pub allow_state_store: bool,
    pub allow_apfs_clone: bool,
    /// Network sockets are unconditionally excluded at ⊥ by default.
    pub allow_network: bool,
}

impl Capabilities {
    /// Default offline Darwin host capability set (`Cap_net = ⊥`).
    pub const OFFLINE_HOST: Capabilities = Capabilities {
        allow_stdio: true,
        allow_state_store: true,
        allow_apfs_clone: true,
        allow_network: false,
    };

    /// Verify guest capability ceiling does not exceed spawning host ceiling (`Cap_guest <= Cap_host`).
    pub fn admits_child(self, child: Capabilities) -> Chu<(), ChuRefutation> {
        if child.allow_network && !self.allow_network {
            return Err(ChuRefutation::CapabilityDenied("Cap_net = ⊥"));
        }
        if child.allow_state_store && !self.allow_state_store {
            return Err(ChuRefutation::CapabilityDenied("state_store"));
        }
        if child.allow_apfs_clone && !self.allow_apfs_clone {
            return Err(ChuRefutation::CapabilityDenied("apfs_clone"));
        }
        if child.allow_stdio && !self.allow_stdio {
            return Err(ChuRefutation::CapabilityDenied("stdio"));
        }
        Ok(())
    }

    pub fn require_network(self) -> Chu<(), ChuRefutation> {
        if self.allow_network {
            Ok(())
        } else {
            Err(ChuRefutation::CapabilityDenied("Cap_net = ⊥ (offline host)"))
        }
    }
}

/// Immutable ▸-sealed stage commit record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StageSeal {
    pub stage: Stage,
    pub parent_hash: [u8; 32],
    pub state_hash: [u8; 32],
    pub monotonic_ns: u64,
}

/// Church-Rosser confluent parallel ⊗ merge of two branch key-value deltas.
/// Disjoint or identical updates merge conflict-free; incompatible mutations
/// pull back to a minimal typed Chu ⊥ conflict cut.
pub fn merge_tensor_branches(
    stage: Stage,
    left: &BTreeMap<String, String>,
    right: &BTreeMap<String, String>,
) -> Chu<BTreeMap<String, String>, ChuRefutation> {
    let mut merged = left.clone();
    for (k, rv) in right {
        if let Some(lv) = merged.get(k) {
            if lv != rv {
                return Err(ChuRefutation::ConflictCut {
                    key: k.clone(),
                    stage: stage.0,
                });
            }
        } else {
            merged.insert(k.clone(), rv.clone());
        }
    }
    Ok(merged)
}

/// Linear resource handle guaranteeing discharge across both + and - paths.
pub struct LinearHandle<T, F: FnOnce(T)> {
    resource: Option<T>,
    discharge: Option<F>,
}

impl<T, F: FnOnce(T)> LinearHandle<T, F> {
    pub fn acquire(resource: T, discharge: F) -> Self {
        Self {
            resource: Some(resource),
            discharge: Some(discharge),
        }
    }

    pub fn get(&self) -> &T {
        self.resource.as_ref().expect("linear handle already discharged")
    }

    pub fn get_mut(&mut self) -> &mut T {
        self.resource.as_mut().expect("linear handle already discharged")
    }

    pub fn release(mut self) {
        if let (Some(r), Some(f)) = (self.resource.take(), self.discharge.take()) {
            f(r);
        }
    }
}

impl<T, F: FnOnce(T)> Drop for LinearHandle<T, F> {
    fn drop(&mut self) {
        if let (Some(r), Some(f)) = (self.resource.take(), self.discharge.take()) {
            f(r);
        }
    }
}
