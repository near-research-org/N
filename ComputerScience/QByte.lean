module
prelude
public import N.Primes

dynamize Qubit         as ψ
    loop One           as ↑
    then Superposition as ─
    then Zero          as ↓
    then Superposition as ─
    loop One           as ↑

dynamize Qubit         as ψ̄
    loop Zero          as ↓
    then Superposition as ─
    then One           as ↑
    then Superposition as ─
    loop Zero          as ↓

structure QPair as ψ²
     with High  as ψ
      and Low   as ψ

structure QNibble as ψ⁴
     with High    as ψ²
      and Low     as ψ²

structure QByte as ψ⁸
     with High  as ψ⁴
      and Low   as ψ⁴

/-! Lift a selector operation through each high/low continuation pair. -/
@[expose] public function QByte.mapHalves :
    ∀ (A : Sort 1), ∀ (_ : ∀ (_ : A), A), ∀ (_ : N.Pair A A), N.Pair A A :=
    fun (A : Sort 1) => fun (f : ∀ (_ : A), A) => fun (x : N.Pair A A) =>
    fun (k : ∀ (_ : A), ∀ (_ : A), Sort 0) =>
    x (fun (a : A) => fun (b : A) => k (f a) (f b))

@[expose] public function QByte.map : ∀ (_ : ∀ (_ : ψ), ψ), ∀ (_ : ψ⁸), ψ⁸ :=
    fun (f : ∀ (_ : ψ), ψ) => QByte.mapHalves ψ⁴ (QByte.mapHalves ψ² (QByte.mapHalves ψ f))

@[expose] public function QByte.counter : ∀ (_ : ψ⁸), ψ⁸ := QByte.map N.Counter

@[expose] public function QByte.cancel : ∀ (_ : ψ⁸), ψ⁸ :=
    QByte.map (fun (q : ψ) => N.combine q (N.Counter q))

@[expose] public function QByte.idle : ψ⁸ :=
    (fun (p : ψ²) => QByte.mk (QNibble.mk p p) (QNibble.mk p p))
        (QPair.mk Qubit.Superposition Qubit.Superposition)
