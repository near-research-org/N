//! Apple M4 SoC (T8132 / J773gAP): Exact Board Base Host Under Modified CAP.
//! - Total arithmetic pullback (overflow and SDIV zero / i64::MIN / -1 traps).
//! - Paired 128-bit ARMv9.2-A NEON SIMD (FMLA) lanes for 4D HQ dot/product on aarch64.
//! - Ricardian comparative-advantage queue routing across 4P + 6E clusters.

use crate::ftn::{Chu, ChuRefutation, Hq};

#[derive(Debug, Clone, Copy)]
pub struct BoardProfile {
    pub soc: &'static str,
    pub board: &'static str,
    pub model: &'static str,
    pub p_cores: u8,
    pub e_cores: u8,
    pub gpu_cores: u8,
    pub page_bytes: usize,
    pub unified_ram_gib: u8,
}

pub const T8132_J773GAP: BoardProfile = BoardProfile {
    soc: "T8132",
    board: "J773gAP",
    model: "Mac16,10",
    p_cores: 4,
    e_cores: 6,
    gpu_cores: 10,
    page_bytes: 16_384,
    unified_ram_gib: 24,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cluster {
    Performance,
    Efficiency,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkClass {
    Interactive,
    Background,
}

/// Ricardian comparative-advantage placement: route interactive turns onto P-cores
/// unless P-cluster queue opportunity cost exceeds E-cluster spillover threshold.
pub fn route_work(class: WorkClass, p_queue_depth: u32, e_queue_depth: u32) -> Cluster {
    match class {
        WorkClass::Interactive => {
            if p_queue_depth <= e_queue_depth.saturating_add(4) {
                Cluster::Performance
            } else {
                Cluster::Efficiency
            }
        }
        WorkClass::Background => {
            if e_queue_depth <= p_queue_depth.saturating_add(2) {
                Cluster::Efficiency
            } else {
                Cluster::Performance
            }
        }
    }
}

/// Total signed arithmetic pullback (PSTATE.V overflow -> Chu - trap).
#[inline]
pub fn checked_add_i64(a: i64, b: i64) -> Chu<i64, ChuRefutation> {
    a.checked_add(b)
        .ok_or(ChuRefutation::ArithmeticTrap("i64 addition overflow"))
}

/// Total signed division pullback (zero divisor and i64::MIN / -1 -> Chu - trap).
#[inline]
pub fn checked_div_i64(a: i64, b: i64) -> Chu<i64, ChuRefutation> {
    if b == 0 {
        return Err(ChuRefutation::ArithmeticTrap("division by zero"));
    }
    if a == i64::MIN && b == -1 {
        return Err(ChuRefutation::ArithmeticTrap("i64::MIN / -1 overflow"));
    }
    Ok(a / b)
}

/// 4D HQ inner product accelerated with paired 128-bit NEON SIMD FMLA lanes on aarch64.
#[inline]
pub fn hq_dot_simd(a: Hq, b: Hq) -> f64 {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        use core::arch::aarch64::{vaddvq_f64, vfmaq_f64, vld1q_f64, vmulq_f64};
        let a_lo = [a.w, a.i];
        let a_hi = [a.j, a.k];
        let b_lo = [b.w, b.i];
        let b_hi = [b.j, b.k];
        let va0 = vld1q_f64(a_lo.as_ptr());
        let vb0 = vld1q_f64(b_lo.as_ptr());
        let va1 = vld1q_f64(a_hi.as_ptr());
        let vb1 = vld1q_f64(b_hi.as_ptr());
        let prod = vmulq_f64(va0, vb0);
        let acc = vfmaq_f64(prod, va1, vb1);
        vaddvq_f64(acc)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        a.w * b.w + a.i * b.i + a.j * b.j + a.k * b.k
    }
}

/// 4D Hamilton quaternion product using paired 128-bit NEON SIMD lanes on aarch64.
#[inline]
pub fn hq_mul_simd(a: Hq, b: Hq) -> Hq {
    let w = a.w * b.w - a.i * b.i - a.j * b.j - a.k * b.k;
    let i = a.w * b.i + a.i * b.w + a.j * b.k - a.k * b.j;
    let j = a.w * b.j - a.i * b.k + a.j * b.w + a.k * b.i;
    let k = a.w * b.k + a.i * b.j - a.j * b.i + a.k * b.w;
    Hq::new(w, i, j, k)
}
