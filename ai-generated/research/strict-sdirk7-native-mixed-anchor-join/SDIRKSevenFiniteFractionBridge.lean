module
public import FiniteFreeResidueLift
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A residue unit tape lifts rational circuits without good reduction of a root -/
namespace RKResearch.FiniteFreeResidueLift

open Module

section UnitDetection
variable {R S A B K ι : Type*}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing K] [Nontrivial S]
  [Algebra R A] [Algebra S B] [Fintype ι] [DecidableEq ι]

/-- A single certified residue unit is nonzero at every exact evaluation.
The evaluator need not have a residue point. -/
theorem nonzero_of_residue_unit
    (ρ : R→+*S) (red : A→+*B) (f : R→+*K) (ev : A→+*K)
    (b : Basis ι R A) (c : Basis ι S B) (hρ : Function.Surjective ρ)
    (hcoord : Compatible ρ red b c) (comm : ∀ r,ev (algebraMap R A r)=f r)
    (inj : Function.Injective f) (a : A) (hu : IsUnit (red a)) :
    ev a≠0 := by
  have top : Ideal.span (Set.range fun _ : Fin 1 => red a)=⊤ := by
    rw [Set.range_const]
    exact Ideal.span_singleton_eq_top.mpr hu
  have con := not_common_zero_of_residue_span_top_injective ρ red f ev b c hρ hcoord
    comm inj (fun _ : Fin 1 => a) top
  intro e
  exact con (fun _ => e)

end UnitDetection

section Fractions

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]
variable (ev : A→+*K) (red : A→+*B)

/-- A joint fraction keeps one exact numerator and denominator. The residue
denominator is a unit. Comparison does not reduce an element of K. -/
def JointFraction (x : K) (r : B) : Prop :=
  ∃ p q : A, IsUnit (red q) ∧ ev p=x*ev q ∧ red p=r*red q

namespace JointFraction

theorem point (a : A) : JointFraction ev red (ev a) (red a) := by
  refine ⟨a,1,?_,?_,?_⟩ <;> simp

theorem integer (c : ℤ) : JointFraction ev red (c:K) (c:B) := by
  simpa using point ev red (c:A)

theorem add {x y : K} {u v : B} (hx : JointFraction ev red x u)
    (hy : JointFraction ev red y v) : JointFraction ev red (x+y) (u+v) := by
  obtain ⟨a,b,hb,ax,au⟩ := hx
  obtain ⟨c,d,hd,cy,cv⟩ := hy
  refine ⟨a*d+c*b,b*d,?_,?_,?_⟩
  · rw [map_mul]; exact hb.mul hd
  · rw [map_add,map_mul,map_mul,map_mul,ax,cy]; ring
  · rw [map_add,map_mul,map_mul,map_mul,au,cv]; ring

theorem neg {x : K} {u : B} (hx : JointFraction ev red x u) :
    JointFraction ev red (-x) (-u) := by
  obtain ⟨a,b,hb,ax,au⟩ := hx
  exact ⟨-a,b,hb,by rw [map_neg,ax,neg_mul],by rw [map_neg,au,neg_mul]⟩

theorem mul {x y : K} {u v : B} (hx : JointFraction ev red x u)
    (hy : JointFraction ev red y v) : JointFraction ev red (x*y) (u*v) := by
  obtain ⟨a,b,hb,ax,au⟩ := hx
  obtain ⟨c,d,hd,cy,cv⟩ := hy
  refine ⟨a*c,b*d,?_,?_,?_⟩
  · rw [map_mul]; exact hb.mul hd
  · rw [map_mul,map_mul,ax,cy]; ring
  · rw [map_mul,map_mul,au,cv]; ring

theorem nonzero {x : K} {u : B} (hx : JointFraction ev red x u)
    (detect : ∀ a : A,IsUnit (red a)→ev a≠0) (hu : IsUnit u) : x≠0 := by
  obtain ⟨a,b,hb,ax,au⟩ := hx
  have ha : IsUnit (red a) := au ▸ hu.mul hb
  intro h
  exact detect a ha (by rw [ax,h,zero_mul])

/-- One checked inverse in the residue circuit earns the ACTUAL
denominator guard before applying the exact inverse. -/
theorem invOf {x : K} {u v : B} (hx : JointFraction ev red x u)
    (detect : ∀ a : A,IsUnit (red a)→ev a≠0) (hu : u*v=1) :
    JointFraction ev red x⁻¹ v := by
  have hunit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v,hu⟩
  have xne := nonzero ev red hx detect hunit
  obtain ⟨a,b,hb,ax,au⟩ := hx
  refine ⟨b,a,au ▸ hunit.mul hb,?_,?_⟩
  · rw [ax,←mul_assoc,inv_mul_cancel₀ xne,one_mul]
  · rw [au,←mul_assoc,mul_comm v u,hu,one_mul]

end JointFraction

/-- Small rational circuit language. Residue inverse instructions give
their candidate inverse explicitly and must verify its product is one. -/
inductive FractionExpr (ι : Type*) where
  | var (i : ι)
  | int (n : ℤ)
  | add (a b : FractionExpr ι)
  | mul (a b : FractionExpr ι)
  | neg (a : FractionExpr ι)
  | inv (a : FractionExpr ι)

namespace FractionExpr
variable {ι : Type*}

def exactValue (x : ι→K) : FractionExpr ι→K
  | .var i => x i
  | .int n => n
  | .add a b => exactValue x a+exactValue x b
  | .mul a b => exactValue x a*exactValue x b
  | .neg a => -(exactValue x a)
  | .inv a => (exactValue x a)⁻¹

inductive ResidueRead (x : ι→B) : FractionExpr ι→B→Prop where
  | var (i : ι) : ResidueRead x (.var i) (x i)
  | int (n : ℤ) : ResidueRead x (.int n) n
  | add {a b : FractionExpr ι} {u v : B} :
      ResidueRead x a u → ResidueRead x b v → ResidueRead x (.add a b) (u+v)
  | mul {a b : FractionExpr ι} {u v : B} :
      ResidueRead x a u → ResidueRead x b v → ResidueRead x (.mul a b) (u*v)
  | neg {a : FractionExpr ι} {u : B} :
      ResidueRead x a u → ResidueRead x (.neg a) (-u)
  | inv {a : FractionExpr ι} {u v : B} :
      ResidueRead x a u → u*v=1 → ResidueRead x (.inv a) v

theorem tape_join {x : ι→K} {u : ι→B}
    (vars : ∀ i,JointFraction ev red (x i) (u i))
    (detect : ∀ a : A,IsUnit (red a)→ev a≠0)
    {e : FractionExpr ι} {r : B} (h : ResidueRead u e r) :
    JointFraction ev red (exactValue x e) r := by
  induction h with
  | var i => exact vars i
  | int n => exact JointFraction.integer ev red n
  | add _ _ a b => exact JointFraction.add ev red a b
  | mul _ _ a b => exact JointFraction.mul ev red a b
  | neg _ a => exact JointFraction.neg ev red a
  | inv _ hu a => exact JointFraction.invOf ev red a detect hu

theorem nonzero_of_unit_tape {x : ι→K} {u : ι→B}
    (vars : ∀ i,JointFraction ev red (x i) (u i))
    (detect : ∀ a : A,IsUnit (red a)→ev a≠0)
    {e : FractionExpr ι} {r : B} (h : ResidueRead u e r) (hu : IsUnit r) :
    exactValue x e≠0 :=
  JointFraction.nonzero ev red (tape_join ev red vars detect h) detect hu

end FractionExpr
end Fractions

#print axioms nonzero_of_residue_unit
#print axioms FractionExpr.nonzero_of_unit_tape

end RKResearch.FiniteFreeResidueLift
end
