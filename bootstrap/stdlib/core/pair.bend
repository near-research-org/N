# Polymorphic Data-pair (`Sigma<&2, &2, A, _ => B>`) projections and combinators.
# Base.Pair.fst / Pair.snd operate on linear `&1` pairs (`A & B`); Stage-0 Data structures use `&2`.
import Base

def sig_fst(-A: Data, -B: Data, p: Sigma<&2, &2, A, _ => B>) -> A:
  (a, _) = p
  a

def sig_snd(-A: Data, -B: Data, p: Sigma<&2, &2, A, _ => B>) -> B:
  (_, b) = p
  b

def sig_swap(-A: Data, -B: Data, p: Sigma<&2, &2, A, _ => B>) -> Sigma<&2, &2, B, _ => A>:
  (a, b) = p
  (b, a)

def sig_map_fst(
  -A: Data, -B: Data, -C: Data, p: Sigma<&2, &2, A, _ => B>, f: A -> C
) -> Sigma<&2, &2, C, _ => B>:
  (a, b) = p
  (f(a), b)

def sig_map_snd(
  -A: Data, -B: Data, -C: Data, p: Sigma<&2, &2, A, _ => B>, f: B -> C
) -> Sigma<&2, &2, A, _ => C>:
  (a, b) = p
  (a, f(b))

def from_pair(-A: Data, -B: Data, p: A & B) -> Sigma<&2, &2, A, _ => B>:
  (a, b) = p
  (a, b)

def to_pair(-A: Data, -B: Data, p: Sigma<&2, &2, A, _ => B>) -> A & B:
  (a, b) = p
  (a, b)
