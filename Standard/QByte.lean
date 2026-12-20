module
prelude
public import N

enumerate Qubit         as ψ
     with One           as ↑
       or Superposition as ─
      and Zero          as ↓

structure QPair as ψ₂
     with High  as ψ
      and Low   as ψ

structure QNibble as ψ₄
     with High    as ψ₂
      and Low     as ψ₂

structure QByte as ψ₈
     with High  as ψ₄
      and Low   as ψ₄

/-! Lift a selector operation through each high/low continuation pair. -/
@[expose] public function QByte.mapHalves :
    ∀ (A : Sort 1), ∀ (_ : ∀ (_ : A), A), ∀ (_ : N.Pair A A), N.Pair A A :=
    fun (A : Sort 1) => fun (f : ∀ (_ : A), A) => fun (x : N.Pair A A) =>
    fun (k : ∀ (_ : A), ∀ (_ : A), Sort 0) =>
    x (fun (a : A) => fun (b : A) => k (f a) (f b))

@[expose] public function QByte.map : ∀ (_ : ∀ (_ : ψ), ψ), ∀ (_ : ψ₈), ψ₈ :=
    fun (f : ∀ (_ : ψ), ψ) => QByte.mapHalves ψ₄ (QByte.mapHalves ψ₂ (QByte.mapHalves ψ f))

@[expose] public function QByte.counter : ∀ (_ : ψ₈), ψ₈ := QByte.map N.Counter

@[expose] public function QByte.cancel : ∀ (_ : ψ₈), ψ₈ :=
    QByte.map (fun (q : ψ) => N.combine q (N.Counter q))

@[expose] public function QByte.idle : ψ₈ :=
    (fun (p : ψ₂) => QByte.mk (QNibble.mk p p) (QNibble.mk p p))
        (QPair.mk Qubit.Superposition Qubit.Superposition)
