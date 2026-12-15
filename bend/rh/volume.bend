import Base
import ./words.bend as P

# 3bf9ddd:nc/nt/grh/star.n. Each ID denotes one independent indeterminate.
def height() -> P.Poly: P.x(0n)
def r() -> P.Poly: P.x(1n)
def log_b() -> P.Poly: P.x(2n)
def delta() -> P.Poly: P.x(3n)
def d() -> P.Poly: P.x(4n)
def n() -> P.Poly: P.x(5n)
def cost() -> P.Poly: P.x(6n)
def missing_rate() -> P.Poly: P.x(7n)
def batches() -> P.Poly: P.x(8n)
def err() -> P.Poly: P.x(9n)
def shift() -> P.Poly: P.x(10n)
def win() -> P.Poly: P.x(11n)
def target() -> P.Poly: P.x(12n)
def width() -> P.Poly: P.x(13n)
def row() -> P.Poly: P.x(15n)
def b() -> P.Poly: P.x(16n)
def budget() -> P.Poly: P.x(20n)

def limit() -> P.Poly: P.mul(log_b(),budget())
def star_cap() -> P.Poly: P.mul(log_b(),limit())
def cap() -> P.Poly: P.mul(d(),missing_rate())

# Each batch pays for at most 3d columns. The two readings on the
# selected family are its Hadamard budget and its total local index cost.
def translate_limit() -> P.Poly: P.mul(P.k(3n),P.mul(d(),batches()))
def volume() -> P.Poly: P.mul(n(),row())
def index_cap() -> P.Poly: P.mul(translate_limit(),budget())

def times_d(x: P.Poly) -> P.Poly: P.mul(d(),x)
def twice(x: P.Poly) -> P.Poly: P.mul(P.k(2n),x)
def h() -> P.Poly: P.add(P.sub(height(),r()),limit())
def missing() -> P.Poly: P.sub(d(),n())

def long_slack() -> P.Poly:
  P.sub(P.add(P.mul(n(),h()),twice(delta())),times_d(P.sub(height(),P.mul(P.k(3n),limit()))))

def fill_slacks() -> P.Poly:
  fill = P.mul(P.sub(cap(),missing()),cost())
  crude = P.mul(missing(),P.add(cost(),h()))
  index = twice(P.sub(index_cap(),delta()))
  P.add(fill,P.add(crude,index))

def losses() -> P.Poly:
  P.add(P.mul(cap(),cost()),twice(index_cap()))

def budget_gap() -> P.Poly:
  P.sub(times_d(P.sub(star_cap(),P.mul(P.k(4n),limit()))),losses())

def star() -> P.Poly:
  goal = P.add(times_d(P.sub(P.mul(P.k(4n),limit()),r())),losses())
  P.sub(goal,P.add(long_slack(),fill_slacks()))

def window_goal() -> P.Poly:
  P.mul(width(),P.sub(target(),err()))

def window_slacks() -> P.Poly:
  scale = P.sub(P.sub(P.mul(width(),target()),star_cap()),P.mul(width(),win()))
  polar = P.mul(width(),P.sub(win(),shift()))
  remainder = P.sub(P.add(r(),P.mul(width(),shift())),P.mul(width(),err()))
  P.add(scale,P.add(polar,remainder))

def window() -> P.Poly:
  P.sub(window_goal(),P.add(P.sub(star_cap(),r()),window_slacks()))

# 6305be4:math/rh/grh/Scales.lean, product_formula_lower_bound.
# The short and long estimates must use one volume on the same rows.
def volume_slacks() -> P.Poly:
  short = P.sub(P.mul(n(),h()),volume())
  forward = P.add(P.add(volume(),twice(delta())),times_d(b()))
  repay = times_d(P.sub(twice(limit()),height()))
  local = times_d(P.sub(limit(),b()))
  P.add(short,P.add(P.add(forward,repay),local))

# Direct certificate. No division by d or width in the polynomial algebra.
def combined() -> P.Poly:
  slacks = P.add(P.add(volume_slacks(),fill_slacks()),P.add(budget_gap(),times_d(window_slacks())))
  P.sub(times_d(window_goal()),slacks)

def star_residual() -> P.Closed(star()): {==}
def window_residual() -> P.Closed(window()): {==}
def volume_residual() -> P.Closed(P.sub(long_slack(),volume_slacks())): {==}
def combined_residual() -> P.Closed(combined()): {==}
