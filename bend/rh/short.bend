import Base
import ./words.bend as P
import ./volume.bend as V

# Inputs for one family of integral columns and its selected translates.
def m() -> P.Poly: P.x(21n)
def a() -> P.Poly: P.x(22n)
def tops() -> P.Poly: P.x(23n)
def mean_log() -> P.Poly: P.x(24n)
def stirling() -> P.Poly: P.x(25n)
def log_factorial() -> P.Poly: P.x(26n)
def log_level() -> P.Poly: P.x(27n)
def offset() -> P.Poly: P.x(28n)
def log_q() -> P.Poly: P.x(29n)
def loss() -> P.Poly: P.x(30n)
def gain() -> P.Poly: P.x(31n)
def projection() -> P.Poly: P.x(32n)
def weyl() -> P.Poly: P.x(33n)
def translates() -> P.Poly: P.x(34n)
def log_a() -> P.Poly: P.x(35n)
def chowla() -> P.Poly: P.x(36n)
def discriminant() -> P.Poly: P.x(37n)

# Keep the order m * mean * a on both routes through the level window.
def mean() -> P.Poly: P.add(mean_log(),discriminant())
def jet() -> P.Poly:
  P.sub(log_factorial(),P.mul(P.sub(chowla(),discriminant()),a()))
def main_ask() -> P.Poly:
  P.mul(P.sub(P.sub(P.sub(log_a(),P.k(1n)),chowla()),mean_log()),a())
def excess() -> P.Poly: P.sub(jet(),main_ask())
def jet_gap() -> P.Poly: P.sub(P.add(P.mul(mean(),a()),stirling()),excess())
def factorial_gap() -> P.Poly:
  P.sub(P.add(P.mul(P.sub(log_a(),P.k(1n)),a()),stirling()),log_factorial())

def base() -> P.Poly: P.sub(V.height(),V.r())
def height() -> P.Poly:
  P.add(base(),P.mul(tops(),P.sub(P.mul(m(),excess()),P.mul(log_level(),a()))))

def correction() -> P.Poly:
  P.mul(tops(),P.add(P.mul(m(),stirling()),P.mul(offset(),a())))

def height_gap() -> P.Poly: P.sub(P.add(base(),V.budget()),height())

# Squared norms. The same normalization enters the local estimate and the
# floor inequality. Its sign is unrestricted.
def input() -> P.Poly: P.add(V.twice(log_q()),V.budget())
def local_limit() -> P.Poly:
  P.add(P.add(input(),height()),P.add(V.twice(gain()),V.budget()))

def row_gap() -> P.Poly: P.sub(V.h(),V.row())
def volume_gap() -> P.Poly: P.sub(P.mul(V.n(),V.h()),V.volume())
def index_gap() -> P.Poly: P.sub(V.index_cap(),V.delta())
