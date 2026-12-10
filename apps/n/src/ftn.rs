//! Modified Hilbert's Second Problem (FTN):
//! Six irreducible primitives (⊤_0, ⊥, ⊗, ∘, ↑, ▸), polarized Chu duality,
//! 4D Hamilton quaternions (HQ) with Hurwitz primes, cumulative universes (↑),
//! and strictly forward causal stages (▸) excluding same-stage self-certification.

use std::fmt;

/// The six irreducible FTN primitives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Primitive {
    /// Unit / positive origin (⊤_0)
    Top0,
    /// Refutation / negative polarity (⊥)
    Bot,
    /// Confluent parallel product (⊗)
    Tensor,
    /// Sequential composition (∘)
    Comp,
    /// Universe lift / abstraction minting (↑)
    Lift,
    /// Irreversible causal stage advance (▸)
    Stage,
}

impl Primitive {
    pub fn symbol(self) -> &'static str {
        match self {
            Primitive::Top0 => "⊤_0",
            Primitive::Bot => "⊥",
            Primitive::Tensor => "⊗",
            Primitive::Comp => "∘",
            Primitive::Lift => "↑",
            Primitive::Stage => "▸",
        }
    }
}

/// Polarized Chu outcome: forward witness (+) or backward refutation (-), never both.
pub type Chu<P, R> = Result<P, R>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChuRefutation {
    /// Attempted same-stage or backward self-certification (s <= s).
    CircularSelfReflection { target: u64, current: u64 },
    /// Attempted self-typing or downward universe collapse (U_k : U_k).
    UniverseCollapse { from: u32, to: u32 },
    /// Arithmetic overflow or division by zero pulled back into a typed - trap.
    ArithmeticTrap(&'static str),
    /// Malformed 1D prefix-free stream during Chu parse pullback.
    ParsePullback(String),
    /// Incompatible mutation conflict cut.
    ConflictCut { key: String, stage: u64 },
    /// Unoffered transition refuted by HATEOAS Chu clash.
    UnofferedTransition(String),
    /// Capability ceiling violation (e.g., Cap_net = ⊥).
    CapabilityDenied(&'static str),
    /// IO or durability barrier failure.
    HostFault(String),
}

impl fmt::Display for ChuRefutation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ChuRefutation::CircularSelfReflection { target, current } => {
                write!(f, "⊥ circular self-reflection: stage {target} cannot be certified at stage {current} (requires {target} < {current})")
            }
            ChuRefutation::UniverseCollapse { from, to } => {
                write!(f, "⊥ universe collapse: cannot lift U_{from} to U_{to}")
            }
            ChuRefutation::ArithmeticTrap(msg) => write!(f, "⊥ arithmetic trap: {msg}"),
            ChuRefutation::ParsePullback(msg) => write!(f, "⊥ parse pullback: {msg}"),
            ChuRefutation::ConflictCut { key, stage } => {
                write!(f, "⊥ conflict cut on '{key}' at stage {stage}")
            }
            ChuRefutation::UnofferedTransition(cmd) => {
                write!(f, "⊥ unoffered transition: '{cmd}'")
            }
            ChuRefutation::CapabilityDenied(cap) => write!(f, "⊥ capability denied: {cap}"),
            ChuRefutation::HostFault(msg) => write!(f, "⊥ host fault: {msg}"),
        }
    }
}

/// Strictly forward causal stage (▸).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Stage(pub u64);

impl Stage {
    pub const ZERO: Stage = Stage(0);

    /// Advance strictly forward (s -> s + 1).
    pub fn advance(self) -> Chu<Stage, ChuRefutation> {
        self.0
            .checked_add(1)
            .map(Stage)
            .ok_or(ChuRefutation::ArithmeticTrap("stage overflow"))
    }

    /// Certify a strictly earlier stage (`target < self`) with zero axioms.
    /// Same-stage (`target == self`) and future-stage (`target > self`) are refuted.
    pub fn certify_earlier(self, target: Stage) -> Chu<StageCertificate, ChuRefutation> {
        if target.0 < self.0 {
            Ok(StageCertificate {
                certified: target,
                certifier: self,
            })
        } else {
            Err(ChuRefutation::CircularSelfReflection {
                target: target.0,
                current: self.0,
            })
        }
    }
}

/// Witness that `certified` was certified consistent at strictly later stage `certifier`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StageCertificate {
    pub certified: Stage,
    pub certifier: Stage,
}

/// Cumulative universe level (↑) excluding self-typing U_k : U_k.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Universe(pub u32);

impl Universe {
    pub const U0: Universe = Universe(0);

    pub fn lift(self) -> Chu<Universe, ChuRefutation> {
        self.0
            .checked_add(1)
            .map(Universe)
            .ok_or(ChuRefutation::UniverseCollapse {
                from: self.0,
                to: self.0,
            })
    }
}

/// Four-dimensional Hamilton quaternion (HQ): w + x*i + y*j + z*k.
/// Preserves associativity, positive-definite multiplicative norm,
/// order-sensitive non-commutativity, and contractive Lyapunov flow.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Hq {
    pub w: f64,
    pub i: f64,
    pub j: f64,
    pub k: f64,
}

impl Hq {
    pub const ZERO: Hq = Hq { w: 0.0, i: 0.0, j: 0.0, k: 0.0 };
    pub const ONE: Hq = Hq { w: 1.0, i: 0.0, j: 0.0, k: 0.0 };
    pub const I: Hq = Hq { w: 0.0, i: 1.0, j: 0.0, k: 0.0 };
    pub const J: Hq = Hq { w: 0.0, i: 0.0, j: 1.0, k: 0.0 };
    pub const K: Hq = Hq { w: 0.0, i: 0.0, j: 0.0, k: 1.0 };

    #[inline]
    pub const fn new(w: f64, i: f64, j: f64, k: f64) -> Self {
        Self { w, i, j, k }
    }

    #[inline]
    pub fn add(self, rhs: Hq) -> Hq {
        Hq::new(self.w + rhs.w, self.i + rhs.i, self.j + rhs.j, self.k + rhs.k)
    }

    #[inline]
    pub fn sub(self, rhs: Hq) -> Hq {
        Hq::new(self.w - rhs.w, self.i - rhs.i, self.j - rhs.j, self.k - rhs.k)
    }

    #[inline]
    pub fn scale(self, s: f64) -> Hq {
        Hq::new(self.w * s, self.i * s, self.j * s, self.k * s)
    }

    #[inline]
    pub fn conj(self) -> Hq {
        Hq::new(self.w, -self.i, -self.j, -self.k)
    }

    #[inline]
    pub fn dot(self, rhs: Hq) -> f64 {
        crate::apple_m4::hq_dot_simd(self, rhs)
    }

    #[inline]
    pub fn norm_sq(self) -> f64 {
        self.dot(self)
    }

    #[inline]
    pub fn norm(self) -> f64 {
        self.norm_sq().sqrt()
    }

    /// Non-commutative, associative Hamilton product.
    #[inline]
    pub fn mul(self, rhs: Hq) -> Hq {
        crate::apple_m4::hq_mul_simd(self, rhs)
    }

    /// Normalize to a unit quaternion (||q|| = 1). Falls back to 1 if zero.
    #[inline]
    pub fn normalize(self) -> Hq {
        let n = self.norm();
        if n > 1e-12 && n.is_finite() {
            self.scale(1.0 / n)
        } else {
            Hq::ONE
        }
    }

    /// Exact multiplicative inverse q^{-1} = q* / ||q||^2 for nonzero q.
    #[inline]
    pub fn inv(self) -> Chu<Hq, ChuRefutation> {
        let n2 = self.norm_sq();
        if n2 > 1e-18 && n2.is_finite() {
            Ok(self.conj().scale(1.0 / n2))
        } else {
            Err(ChuRefutation::ArithmeticTrap("quaternion inverse of zero"))
        }
    }

    /// Contractive Lyapunov step: S' = (1 - gamma) * S + gamma * target, 0 < gamma <= 1.
    #[inline]
    pub fn contract_toward(self, target: Hq, gamma: f64) -> Hq {
        let g = gamma.clamp(0.0, 1.0);
        self.scale(1.0 - g).add(target.scale(g))
    }

    /// Deterministic unit 4D HQ projection from arbitrary UTF-8 bytes via SHA-256.
    pub fn from_bytes_unit(bytes: &[u8]) -> Hq {
        let digest = crate::macos::sha256(bytes);
        let c0 = i64::from_le_bytes(digest[0..8].try_into().unwrap()) as f64;
        let c1 = i64::from_le_bytes(digest[8..16].try_into().unwrap()) as f64;
        let c2 = i64::from_le_bytes(digest[16..24].try_into().unwrap()) as f64;
        let c3 = i64::from_le_bytes(digest[24..32].try_into().unwrap()) as f64;
        Hq::new(c0, c1, c2, c3).normalize()
    }
}

/// Hurwitz integer quaternion (norm = (a^2 + b^2 + c^2 + d^2) / 4 when doubled).
/// Used for exact finite multiplicative factorization without Hilbert-Hotel absorption.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HurwitzQ {
    /// Stored doubled (all even = Lipschitz integer, all odd = half-integer Hurwitz).
    pub a2: i64,
    pub b2: i64,
    pub c2: i64,
    pub d2: i64,
}

impl HurwitzQ {
    pub fn lipschitz(a: i64, b: i64, c: i64, d: i64) -> Self {
        Self { a2: a * 2, b2: b * 2, c2: c * 2, d2: d * 2 }
    }

    pub fn norm(&self) -> u128 {
        let s = (self.a2 as i128).pow(2)
            + (self.b2 as i128).pow(2)
            + (self.c2 as i128).pow(2)
            + (self.d2 as i128).pow(2);
        (s / 4) as u128
    }

    pub fn is_prime_norm(&self) -> bool {
        let n = self.norm();
        if n < 2 {
            return false;
        }
        let mut d = 2u128;
        while d * d <= n {
            if n % d == 0 {
                return false;
            }
            d += 1;
        }
        true
    }
}

/// Minimal 6-primitive prefix-free DAG expression (Generalized Shannon Source Coding).
/// Zero parentheses, zero redundant operator tokens: parse(print(g)) == Ok(g).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DagNode {
    Top0,
    Bot,
    Sym(String),
    Tensor(Box<DagNode>, Box<DagNode>),
    Comp(Box<DagNode>, Box<DagNode>),
    Lift(String, Box<DagNode>),
    Stage(u64, Box<DagNode>),
}

impl DagNode {
    /// Lossless prefix-free 1D contiguous DFS projection (zero parentheses).
    pub fn print_1d(&self) -> String {
        let mut out = Vec::new();
        self.emit_tokens(&mut out);
        out.join(" ")
    }

    fn emit_tokens(&self, out: &mut Vec<String>) {
        match self {
            DagNode::Top0 => out.push("⊤_0".to_string()),
            DagNode::Bot => out.push("⊥".to_string()),
            DagNode::Sym(s) => out.push(s.clone()),
            DagNode::Tensor(a, b) => {
                out.push("⊗".to_string());
                a.emit_tokens(out);
                b.emit_tokens(out);
            }
            DagNode::Comp(a, b) => {
                out.push("∘".to_string());
                a.emit_tokens(out);
                b.emit_tokens(out);
            }
            DagNode::Lift(name, body) => {
                out.push("↑".to_string());
                out.push(name.clone());
                body.emit_tokens(out);
            }
            DagNode::Stage(s, body) => {
                out.push("▸".to_string());
                out.push(s.to_string());
                body.emit_tokens(out);
            }
        }
    }

    /// Lossless Chu pullback parser: `parse_1d(&g.print_1d()) == Ok(g)`.
    pub fn parse_1d(input: &str) -> Chu<DagNode, ChuRefutation> {
        let toks: Vec<&str> = input.split_whitespace().collect();
        if toks.is_empty() {
            return Err(ChuRefutation::ParsePullback("empty stream".to_string()));
        }
        let mut pos = 0usize;
        let node = Self::parse_at(&toks, &mut pos)?;
        if pos != toks.len() {
            return Err(ChuRefutation::ParsePullback(format!(
                "trailing symbol '{}'",
                toks[pos]
            )));
        }
        Ok(node)
    }

    fn parse_at(toks: &[&str], pos: &mut usize) -> Chu<DagNode, ChuRefutation> {
        let tok = *toks
            .get(*pos)
            .ok_or_else(|| ChuRefutation::ParsePullback("unexpected end of stream".to_string()))?;
        *pos += 1;
        match tok {
            "⊤_0" => Ok(DagNode::Top0),
            "⊥" => Ok(DagNode::Bot),
            "⊗" => {
                let a = Self::parse_at(toks, pos)?;
                let b = Self::parse_at(toks, pos)?;
                Ok(DagNode::Tensor(Box::new(a), Box::new(b)))
            }
            "∘" => {
                let a = Self::parse_at(toks, pos)?;
                let b = Self::parse_at(toks, pos)?;
                Ok(DagNode::Comp(Box::new(a), Box::new(b)))
            }
            "↑" => {
                let name = *toks
                    .get(*pos)
                    .ok_or_else(|| ChuRefutation::ParsePullback("missing ↑ symbol name".to_string()))?;
                *pos += 1;
                let body = Self::parse_at(toks, pos)?;
                Ok(DagNode::Lift(name.to_string(), Box::new(body)))
            }
            "▸" => {
                let s_tok = *toks
                    .get(*pos)
                    .ok_or_else(|| ChuRefutation::ParsePullback("missing ▸ stage index".to_string()))?;
                *pos += 1;
                let s = s_tok.parse::<u64>().map_err(|_| {
                    ChuRefutation::ParsePullback(format!("invalid ▸ stage '{s_tok}'"))
                })?;
                let body = Self::parse_at(toks, pos)?;
                Ok(DagNode::Stage(s, Box::new(body)))
            }
            other => Ok(DagNode::Sym(other.to_string())),
        }
    }
}
