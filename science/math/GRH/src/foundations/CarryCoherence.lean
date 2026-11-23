prelude
import CommutativeMonoids

set_option autoImplicit false

/-! Pure native curiosity: flat ring words hide parentheses, while carrying seems ordered.
Rebracketing is a canonical spin isomorphism; naive exchange of coordinates is not.
All constructions below use the existing Spin and Isomorphism structures.
-/
namespace FTM.CarryCoherence

universe u v w t

def identity {α : Type u} (a : Spin α) : Isomorphism a a where
  forward := fun x => x
  backward := fun x => x
  backward_forward := fun _ => rfl
  forward_backward := fun _ => rfl
  preserves_spin := fun _ => rfl

def compose {α : Type u} {β : Type v} {γ : Type w}
    {a : Spin α} {b : Spin β} {c : Spin γ}
    (e : Isomorphism a b) (f : Isomorphism b c) : Isomorphism a c where
  forward := fun x => f.forward (e.forward x)
  backward := fun x => e.backward (f.backward x)
  backward_forward := by intro x; rw [f.backward_forward, e.backward_forward]
  forward_backward := by intro x; rw [e.forward_backward, f.forward_backward]
  preserves_spin := by
    intro x
    exact (congrArg f.forward (e.preserves_spin x)).trans (f.preserves_spin (e.forward x))

def inverse {α : Type u} {β : Type v} {a : Spin α} {b : Spin β}
    (e : Isomorphism a b) : Isomorphism b a where
  forward := e.backward
  backward := e.forward
  backward_forward := e.forward_backward
  forward_backward := e.backward_forward
  preserves_spin := by
    intro y
    have h := congrArg e.backward (e.preserves_spin (e.backward y))
    rw [e.backward_forward, e.forward_backward] at h
    exact h.symm

/-- Rebracketing preserves every carry, provided the composite origin is the pair of origins. -/
def associator {α : Type u} {β : Type v} {γ : Type w}
    [DecidableEq α] [DecidableEq β] [DecidableEq (α × β)]
    (a : Spin α) (b : Spin β) (c : Spin γ) (oa : α) (ob : β) :
    Isomorphism ((a.together b oa).together c (oa, ob))
      (a.together (b.together c ob) oa) where
  forward := fun ((x,y),z) => (x,(y,z))
  backward := fun (x,(y,z)) => ((x,y),z)
  backward_forward := fun _ => rfl
  forward_backward := fun _ => rfl
  preserves_spin := by
    intro ((x,y),z)
    change (a.forward x, (if a.forward x = oa then b.forward y else y,
      if (a.forward x, if a.forward x = oa then b.forward y else y) = (oa,ob)
      then c.forward z else z)) =
      (a.forward x, if a.forward x = oa then
        (b.forward y, if b.forward y = ob then c.forward z else z) else (y,z))
    cases decEq (a.forward x) oa with
    | isTrue ha =>
      rw [ite_eq_left ha]
      cases decEq (b.forward y) ob with
      | isTrue hb =>
        have hp : (a.forward x,b.forward y) = (oa,ob) := by rw [ha, hb]
        rw [ite_eq_left hp, ite_eq_left hb, ite_eq_left ha]
      | isFalse hb =>
        have hp : (a.forward x,b.forward y) ≠ (oa,ob) := fun h => hb (congrArg Prod.snd h)
        rw [ite_eq_right hp, ite_eq_right hb, ite_eq_left ha]
    | isFalse ha =>
      rw [ite_eq_right ha]
      have hp : (a.forward x,y) ≠ (oa,ob) := fun h => ha (congrArg Prod.fst h)
      rw [ite_eq_right hp, ite_eq_right ha]

/-- An origin-preserving isomorphism in the low dial transports the carry trigger. -/
def togetherMap {α : Type u} {β : Type v} {γ : Type w} {δ : Type t}
    [DecidableEq α] [DecidableEq γ]
    {a : Spin α} {b : Spin β} {c : Spin γ} {d : Spin δ}
    (e : Isomorphism a c) (f : Isomorphism b d) (oa : α) (oc : γ)
    (ho : e.forward oa = oc) : Isomorphism (a.together b oa) (c.together d oc) where
  forward := fun (x,y) => (e.forward x,f.forward y)
  backward := fun (x,y) => (e.backward x,f.backward y)
  backward_forward := by intro (x,y); change (e.backward (e.forward x), f.backward (f.forward y)) = _
                         rw [e.backward_forward, f.backward_forward]
  forward_backward := by intro (x,y); change (e.forward (e.backward x), f.forward (f.backward y)) = _
                         rw [e.forward_backward, f.forward_backward]
  preserves_spin := by
    intro (x,y)
    change (e.forward (a.forward x), f.forward (if a.forward x = oa then b.forward y else y)) =
      (c.forward (e.forward x), if c.forward (e.forward x) = oc then d.forward (f.forward y) else f.forward y)
    cases decEq (a.forward x) oa with
    | isTrue ha =>
      have hc : c.forward (e.forward x) = oc :=
        (e.preserves_spin x).symm.trans ((congrArg e.forward ha).trans ho)
      rw [ite_eq_left ha, ite_eq_left hc, e.preserves_spin, f.preserves_spin]
    | isFalse ha =>
      have hc : c.forward (e.forward x) ≠ oc := by
        intro h
        have hh : e.forward (a.forward x) = e.forward oa := (e.preserves_spin x).trans (h.trans ho.symm)
        have hhh := congrArg e.backward hh
        rw [e.backward_forward, e.backward_forward] at hhh
        exact ha hhh
      rw [ite_eq_right ha, ite_eq_right hc, e.preserves_spin]

/-- Both routes below are actual native spin isomorphisms with the same endpoints. -/
def pentagonShort {α : Type u} {β : Type v} {γ : Type w} {δ : Type t}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq (α × β)] [DecidableEq ((α × β) × γ)]
    (a : Spin α) (b : Spin β) (c : Spin γ) (d : Spin δ)
    (oa : α) (ob : β) (oc : γ) :
    Isomorphism (((a.together b oa).together c (oa,ob)).together d ((oa,ob),oc))
      (a.together (b.together (c.together d oc) ob) oa) :=
  compose (associator (a.together b oa) c d (oa,ob) oc)
    (associator a b (c.together d oc) oa ob)

def pentagonLong {α : Type u} {β : Type v} {γ : Type w} {δ : Type t}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq (α × β)] [DecidableEq ((α × β) × γ)]
    [DecidableEq (β × γ)] [DecidableEq (α × (β × γ))]
    (a : Spin α) (b : Spin β) (c : Spin γ) (d : Spin δ)
    (oa : α) (ob : β) (oc : γ) :
    Isomorphism (((a.together b oa).together c (oa,ob)).together d ((oa,ob),oc))
      (a.together (b.together (c.together d oc) ob) oa) :=
  compose
    (togetherMap (associator a b c oa ob) (identity d) ((oa,ob),oc) (oa,(ob,oc)) rfl)
    (compose (associator a (b.together c ob) d oa (ob,oc))
      (togetherMap (identity a) (associator b c d ob oc) oa oa rfl))

/-- The pentagon commutes pointwise: both forward routes are the same rebracketing.
No functional extensionality or extra associativity axiom is used. -/
theorem pentagon {α : Type u} {β : Type v} {γ : Type w} {δ : Type t}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq (α × β)] [DecidableEq ((α × β) × γ)]
    [DecidableEq (β × γ)] [DecidableEq (α × (β × γ))]
    (a : Spin α) (b : Spin β) (c : Spin γ) (d : Spin δ)
    (oa : α) (ob : β) (oc : γ) (x : ((α × β) × γ) × δ) :
    (pentagonShort a b c d oa ob oc).forward x =
      (pentagonLong a b c d oa ob oc).forward x := rfl

/-- The backward maps agree as well, so the coherence holds in both directions. -/
theorem pentagon_backward {α : Type u} {β : Type v} {γ : Type w} {δ : Type t}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq (α × β)] [DecidableEq ((α × β) × γ)]
    [DecidableEq (β × γ)] [DecidableEq (α × (β × γ))]
    (a : Spin α) (b : Spin β) (c : Spin γ) (d : Spin δ)
    (oa : α) (ob : β) (oc : γ) (x : α × (β × (γ × δ))) :
    (pentagonShort a b c d oa ob oc).backward x =
      (pentagonLong a b c d oa ob oc).backward x := rfl

/-- At moving origins, a Cartesian flip cannot intertwine carry spins.
This obstruction applies to arbitrary spins, not just the two- and three-rings. -/
theorem naiveFlip_fails_of_moves_origins {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β]
    (a : Spin α) (b : Spin β) (oa : α) (ob : β)
    (ha : a.forward oa ≠ oa) (hb : b.forward ob ≠ ob) :
    (fun x : α × β => (x.2,x.1)) ((a.together b oa).forward (oa,ob)) ≠
      (b.together a ob).forward (ob,oa) := by
  change (if a.forward oa = oa then b.forward ob else ob, a.forward oa) ≠
    (b.forward ob, if b.forward ob = ob then a.forward oa else oa)
  rw [ite_eq_right ha]
  intro h
  exact hb (congrArg Prod.fst h).symm

/-- Misaligning the composite origin breaks the associator whenever the high dial moves.
The witness is the predecessor of both correct lower origins. -/
theorem wrong_origin_breaks_associator {α : Type u} {β : Type v} {γ : Type w}
    [DecidableEq α] [DecidableEq β] [DecidableEq (α × β)]
    (a : Spin α) (b : Spin β) (c : Spin γ)
    (oa : α) (ob bad : β) (z : γ) (hbad : ob ≠ bad) (hc : c.forward z ≠ z) :
    (fun x : (α × β) × γ => (x.1.1,(x.1.2,x.2)))
      (((a.together b oa).together c (oa,bad)).forward
        ((a.backward oa,b.backward ob),z)) ≠
    (a.together (b.together c ob) oa).forward
      (a.backward oa,(b.backward ob,z)) := by
  change (a.forward (a.backward oa),
      (if a.forward (a.backward oa) = oa then b.forward (b.backward ob) else b.backward ob,
        if (a.forward (a.backward oa),
          if a.forward (a.backward oa) = oa then b.forward (b.backward ob) else b.backward ob)
            = (oa,bad) then c.forward z else z)) ≠
    (a.forward (a.backward oa), if a.forward (a.backward oa) = oa then
      (b.forward (b.backward ob), if b.forward (b.backward ob) = ob then c.forward z else z)
      else (b.backward ob,z))
  rw [a.forward_backward, b.forward_backward, ite_eq_left (Eq.refl oa),
    ite_eq_left (Eq.refl oa), ite_eq_left (Eq.refl ob)]
  have hp : (oa,ob) ≠ (oa,bad) := fun h => hbad (congrArg Prod.snd h)
  rw [ite_eq_right hp]
  intro h
  exact hc (congrArg (fun x : α × (β × γ) => x.2.2) h).symm

open CommutativeMonoids

/-- The actual commutor is not the Cartesian coordinate flip. Carry order matters. -/
theorem naive_flip_fails :
    (fun x : (p.together q).Carrier => (x.2,x.1))
      ((p.together q).spin.forward (p.together q).origin) ≠
    (q.together p).spin.forward ((p.together q).origin.2,(p.together q).origin.1) := by
  change (Three.a,Two.b) ≠ (Three.b,Two.a)
  intro h
  have hh := congrArg Prod.fst h
  cases hh

/-- The native word τ2τ3τ2 ≅ τ2τ2τ3, implemented by rebracketing and the true commutor. -/
def threeDialReordering : Isomorphism ((p.together q).together p).spin
    ((p.together p).together q).spin := by
  letI : DecidableEq p.Carrier := p.decideEq
  letI : DecidableEq q.Carrier := q.decideEq
  letI : DecidableEq (p.Carrier × q.Carrier) := (p.together q).decideEq
  letI : DecidableEq (p.Carrier × p.Carrier) := (p.together p).decideEq
  exact compose (associator p.spin q.spin p.spin p.origin q.origin)
    (compose (togetherMap (identity p.spin) (inverse swap) p.origin p.origin rfl)
      (inverse (associator p.spin p.spin q.spin p.origin p.origin)))

theorem threeDial_origin :
    threeDialReordering.forward ((p.together q).together p).origin =
      ((p.together p).together q).origin := rfl

#print axioms associator
#print axioms togetherMap
#print axioms pentagonShort
#print axioms pentagonLong
#print axioms pentagon
#print axioms pentagon_backward
#print axioms naiveFlip_fails_of_moves_origins
#print axioms wrong_origin_breaks_associator
#print axioms naive_flip_fails
#print axioms threeDialReordering
#print axioms threeDial_origin
end FTM.CarryCoherence
