import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Isolated-Photon Dataset (`ToE/data/photon_data.bend`)
#
# Stores independently replicated, invertible/model-free raw lab observables
# for isolated photons as exact Bend 2 `Data` records (ZERO axioms, ZERO edits
# to `kernel/`).
#
# Citations:
#   1. Sinha, Couteau, Jennewein, Laflamme & Weihs (2010), Science 329, 418:
#      Heralded single-photon triple-slit Sorkin parameter:
#        kappa = 0.0064 +/- 0.0120 (tests quadratic Born norm I_3 == 0).
#   2. Somaschi et al. (2016), Nature Photonics 10, 340 (replicating Hong,
#      Ou & Mandel 1987, PRL 59, 2044):
#      Raw two-photon HOM indistinguishability visibility:
#        V_HOM = 0.9956 +/- 0.0045.
#   3. Grangier, Roger & Aspect (1986), Europhys. Lett. 1, 173:
#      Classic heralded single-photon 50:50 beamsplitter anticorrelation:
#        alpha = g^(2)(0) = 0.18 +/- 0.06 (>13 sigma below classical >= 1).
#   4. Schweickert et al. (2018), Appl. Phys. Lett. 112, 093106:
#      Raw solid-state single-photon source (zero background subtraction):
#        g^(2)(0) = (7.5 +/- 1.6) x 10^-5 (strict upper limit < 10^-4).
#   5. Precision Single-Photon Malus Polarizer Ratios (replicated standard):
#      45 deg: 0.500 +/- 0.005; 30 deg: 0.750 +/- 0.005; 90 deg extinction < 10^-3.
#   6. Abdo et al. (2009), Nature 462, 331 (Fermi-LAT GRB 090510):
#      30.5 GeV vs keV photons across 7.3 Gyr arriving within 0.829 s:
#        |Delta c / c| < 4 x 10^-18 (energy-independent vacuum kinematics).
# ============================================================================

def pos_64() -> B.Pos: M.pos_d(B.Pos.six(), B.Pos.four())
def pos_120() -> B.Pos: M.pos_d0(M.pos_d(B.Pos.one(), B.Pos.two()))
def pos_9956() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.nine()), B.Pos.five()), B.Pos.six())
def pos_45() -> B.Pos: B.Pos.fortyfive()
def pos_18() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.eight())
def pos_500() -> B.Pos: M.pos_d0(M.pos_d0(B.Pos.five()))
def pos_750() -> B.Pos: M.pos_d0(M.pos_d(B.Pos.seven(), B.Pos.five()))

# 1. Sinha et al. (2010) Science 329, 418: triple-slit Sorkin kappa = 0.0064 +/- 0.0120
def obs_sorkin_sinha2010() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_64(), M.pos_10000()),
    M.q_frac(pos_120(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_120(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2. Somaschi et al. (2016) Nature Photonics 10, 340 (HOM 1987 replication):
#    V_HOM = 0.9956 +/- 0.0045
def obs_hom_somaschi2016() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_9956(), M.pos_10000()),
    M.q_frac(pos_45(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_45(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3. Grangier, Roger & Aspect (1986) EPL 1, 173:
#    alpha = g^(2)(0) = 0.18 +/- 0.06 (tests indivisible quantum vs classical >= 1)
def obs_g2_grangier1986() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_18(), M.pos_100()),
    M.q_frac(B.Pos.six(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.six(), M.pos_100()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4. Schweickert et al. (2018) APL 112, 093106:
#    raw g^(2)(0) = (7.5 +/- 1.6) x 10^-5 -> ideal bound < 10^-4
def obs_g2_schweickert2018_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{B.Pos.one(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5a. Malus's Law at 45 deg: T(45 deg) = 0.500 +/- 0.005
def obs_malus_45deg() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_500(), M.pos_1000()),
    M.q_frac(B.Pos.five(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.five(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5b. Malus's Law at 30 deg: T(30 deg) = 0.750 +/- 0.005
def obs_malus_30deg() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_750(), M.pos_1000()),
    M.q_frac(B.Pos.five(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.five(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5c. Malus's Law at 90 deg (crossed polarizers): extinction < 10^-3
def obs_malus_90deg_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{B.Pos.one(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 6. Abdo et al. (2009) Nature 462, 331 (Fermi-LAT GRB 090510):
#    |Delta c / c| < 4 x 10^-18 across 10^7x energy span (keV to 30.5 GeV)
def obs_grb090510_dispersion_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{B.Pos.four(), M.pos_1e18()},
    M.ModelFree{},
    M.Replicated{}
  }
