import grand.SplitBrandt

/-! The universal regular tree of nonbacktracking words in the p+1 local
Brandt lines. The symmetric adjacency form on every finite ball has the
tempered bound 2√p. Passing the bound to a global quotient requires an
independent argument for its nonconstant eigenfunctions. -/

set_option autoImplicit false
namespace RH.Grand.Brandt.Tree
open RH.GRH Kernel.Operators Lean.Grind Std

abbrev Word (p : Nat) := List (SplitLine p)

/-- A word records its most recent edge first. The reverse edge is the
unique parent and is omitted from the forward neighbours. -/
def branches (p : Nat) : Word p → List (SplitLine p)
  | [] => lines p
  | a::_ => (lines p).erase a

theorem branches_nonroot {p : Nat} (a : SplitLine p) (v : Word p) :
    (branches p (a::v)).length=p := by
  have mem : a∈lines p := by cases a <;> simp [lines]
  simp [branches,List.length_erase_of_mem mem,lines_degree]

noncomputable def mass {p : Nat} (f : Word p → Real) : Nat → Word p → Real
  | 0,v => f v^2
  | n+1,v => f v^2+listSum (fun a => mass f n (a::v)) (branches p v)

/-- Summing f(u)g(v)+f(v)g(u) once on every undirected edge gives the
zero-boundary adjacency form. The recursion counts no reverse edge twice. -/
noncomputable def adjacency {p : Nat} (f g : Word p → Real) : Nat → Word p → Real
  | 0,_ => 0
  | n+1,v => listSum (fun a => f v*g (a::v)+g v*f (a::v)+adjacency f g n (a::v)) (branches p v)

theorem adjacency_symmetric {p : Nat} (f g : Word p → Real) (n : Nat) (v : Word p) :
    adjacency f g n v=adjacency g f n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    apply listSum_congr_on; intro a _
    rw [ih]; grind only

private theorem edge_bound {t P s x y : Real} (ht : t*t=P) (sign : s=1 ∨ s= -1) :
    s*t*(x*y+x*y) ≤ x^2 + P*y^2 := by
  rcases sign with e|e
  · have eq : x^2+P*y^2-t*(x*y+x*y)=(x-t*y)^2 := by rw [← ht]; grind only
    have := OrderedRing.sq_nonneg (a:=x-t*y); rw [← eq] at this; rw [e]; grind only
  · have eq : x^2+P*y^2+t*(x*y+x*y)=(x+t*y)^2 := by rw [← ht]; grind only
    have := OrderedRing.sq_nonneg (a:=x+t*y); rw [← eq] at this; rw [e]; grind only

private theorem subtree_bound {p : Nat} (f : Word p → Real) (n : Nat) (v : Word p)
    (t s : Real) (ht : t*t=(p:Real)) (sign : s=1 ∨ s= -1) :
    s*t*adjacency f f n v ≤ 2*(p:Real)*mass f n v -
      (2*(p:Real)-((branches p v).length:Real))*f v^2 := by
  induction n generalizing v with
  | zero =>
    simp only [adjacency,mass,Semiring.mul_zero]
    have sq := OrderedRing.sq_nonneg (a:=f v)
    have h := OrderedRing.natCast_nonneg (R:=Real) (a:=(branches p v).length)
    have := OrderedRing.mul_nonneg h sq
    grind only
  | succ n ih =>
    have each (a : SplitLine p) :
        (s*t)*(f v*f (a::v)+f v*f (a::v)+adjacency f f n (a::v)) ≤
        f v^2+(2*(p:Real))*mass f n (a::v) := by
      have sub := ih (a::v)
      rw [branches_nonroot] at sub
      have edge := edge_bound (x:=f v) (y:=f (a::v)) ht sign
      grind only
    have total := listSum_mono (branches p v) (fun a _ => each a)
    rw [listSum_scale] at total
    conv at total => rhs; rw [listSum_add,listSum_const,listSum_scale]
    change s*t*listSum _ _ ≤ 2*(p:Real)*(f v^2+listSum _ _) - _
    grind only

/-- The locally split Hamilton algebra supplies the p+1 labels. The
tree argument itself works for any p≥1. -/
theorem tempered_ball (p : Nat) (hp : 1≤p) (f : Word p → Real) (n : Nat) :
    -(2*Real.sqrt (p:Real))*mass f n [] ≤ adjacency f f n [] ∧
      adjacency f f n [] ≤ 2*Real.sqrt (p:Real)*mass f n [] := by
  let t := Real.sqrt (p:Real)
  have pp : (1:Real)≤p := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp
    have := OrderedRing.natCast_nonneg (R:=Real) (a:=j)
    rw [Semiring.natCast_add,Semiring.natCast_one]; grind only
  have nn : 0≤(p:Real) := by grind only
  have ht : t*t=(p:Real) := Real.sqrt_sq nn
  have tp : 0<t := by
    have tn : 0≤t := Real.sqrt_nonneg _
    by_cases z : t=0
    · rw [z,Semiring.zero_mul] at ht; grind only
    · exact lt_of_le_of_ne tn (Ne.symm z)
  have signed (s : Real) (sign : s=1 ∨ s= -1) :
      s*adjacency f f n []≤2*t*mass f n [] := by
    have bound := subtree_bound f n [] t s ht sign
    rw [show branches p []=lines p from rfl,lines_degree,Semiring.natCast_succ] at bound
    have order := OrderedRing.mul_nonneg (show 0≤(p:Real)-1 by grind only) (OrderedRing.sq_nonneg (a:=f []))
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left tp).mp
    have eq : t*(2*t*mass f n []) = 2*(p:Real)*mass f n [] := by rw [← ht]; grind only
    rw [eq]; grind only
  have lo := signed (-1) (.inr rfl)
  have hi := signed 1 (.inl rfl)
  change -(2*t)*_ ≤ _ ∧ _ ≤ 2*t*_
  grind only

/-- Any eigenfunction of a ball with positive squared mass has its
eigenvalue in the same interval, by testing the eigen-equation against itself. -/
theorem eigenvalue_interval (p : Nat) (hp : 1≤p) (f : Word p → Real) (n : Nat) (ev : Real)
    (positive : 0<mass f n []) (energy : adjacency f f n []=ev*mass f n []) :
    -(2*Real.sqrt (p:Real))≤ev ∧ ev≤2*Real.sqrt (p:Real) := by
  obtain ⟨lo,hi⟩ := tempered_ball p hp f n
  rw [energy] at lo hi
  exact ⟨(Field.IsOrdered.mul_le_mul_iff_of_pos_right positive).mp lo,
    (Field.IsOrdered.mul_le_mul_iff_of_pos_right positive).mp hi⟩

#print axioms adjacency_symmetric
#print axioms tempered_ball
#print axioms eigenvalue_interval
end RH.Grand.Brandt.Tree
