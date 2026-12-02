module

public import RKTwoEndedForwardCubicShape
public import RKCert.NodalPrimitive

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A five-point hull's paid moments yield two explicit Hankel minors -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial RKCert.Endpoint
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def twoEndedHullThree (x y : K) : K[X] := X*(X-C x)*(X-C y)

def twoEndedHankelMoment (P : K[X]) (x y : K) (k : ℕ) : K :=
  (primitive (X^k*(P*twoEndedHullThree x y))).eval 1

def twoEndedHankelMinor (m : ℕ→K) (j : ℕ) : K :=
  m 0*(m 2*m (j+2)-m 3*m (j+1))-
    m 1*(m 1*m (j+2)-m 3*m j)+m 2*(m 1*m (j+1)-m 2*m j)

private theorem hankel_minor_zero_from_recurrence (m : ℕ→K) (a d : K) {j : ℕ}
    (e0 : m (0+2)-a*m (0+1)+d*m 0=0)
    (e1 : m (1+2)-a*m (1+1)+d*m 1=0)
    (ej : m (j+2)-a*m (j+1)+d*m j=0) : twoEndedHankelMinor m j=0 := by
  dsimp only [twoEndedHankelMinor]
  simp only [Nat.reduceAdd] at e0 e1
  linear_combination (m 1*m (j+1)-m 2*m j)*e0-
    (m 0*m (j+1)-m 1*m j)*e1+(m 0*m 2-(m 1)^2)*ej

private theorem hull_erase {T : Finset K} {z : K} (hz : z∈T) :
    nodalHull T=(X-C z)*nodalHull (T.erase z) := by
  let E := T.erase z
  have recover : insert z E=T := Finset.insert_erase hz
  conv_lhs => rw [←recover,nodalHull,Finset.prod_insert (by simp [E])]
  rfl

/-- The two unlisted dormant clocks give one common quadratic
recurrence for the first six moments; all literal minors vanish.
This does not divide by a moment or assume an exact rank. -/
theorem two_ended_five_dormant_hankel_minors (T : Finset K) (five : T.card=5)
    (zero : 0∈T) {x y : K} (hx : x∈T) (hy : y∈T) (x0 : x≠0) (y0 : y≠0) (xy : x≠y)
    (P : K[X]) (paid : ∀ k≤3,(primitive (X^k*(P*nodalHull T))).eval 1=0) :
    twoEndedHankelMinor (twoEndedHankelMoment P x y) 2=0 ∧
      twoEndedHankelMinor (twoEndedHankelMoment P x y) 3=0 := by
  let T₀ := T.erase 0
  let Tₓ := T₀.erase x
  let E := Tₓ.erase y
  have xn : x∈T₀ := Finset.mem_erase.mpr ⟨x0,hx⟩
  have yn : y∈Tₓ := Finset.mem_erase.mpr ⟨Ne.symm xy,Finset.mem_erase.mpr ⟨y0,hy⟩⟩
  have two : E.card=2 := by
    change (((T.erase 0).erase x).erase y).card=2
    rw [Finset.card_erase_of_mem yn,Finset.card_erase_of_mem xn,Finset.card_erase_of_mem zero,five]
  obtain ⟨z,w,ne,pair⟩ := Finset.card_eq_two.mp two
  have h₀ : nodalHull T=X*nodalHull T₀ := by simpa only [T₀,map_zero,sub_zero] using hull_erase zero
  have hₓ : nodalHull T₀=(X-C x)*nodalHull Tₓ := hull_erase xn
  have hᵧ : nodalHull Tₓ=(X-C y)*nodalHull E := hull_erase yn
  have wrapped : nodalHull E=(X-C z)*(X-C w) := by
    rw [pair,nodalHull,Finset.prod_insert (by simp [ne]),Finset.prod_singleton]
  have hull : nodalHull T=twoEndedHullThree x y*((X-C z)*(X-C w)) := by
    rw [h₀,hₓ,hᵧ,wrapped,twoEndedHullThree]
    ring
  let m := twoEndedHankelMoment P x y
  have recurrence (k : ℕ) (small : k≤3) :
      m (k+2)-(z+w)*m (k+1)+z*w*m k=0 := by
    have form : X^k*(P*nodalHull T)=
      X^(k+2)*(P*twoEndedHullThree x y)-
        C (z+w)*(X^(k+1)*(P*twoEndedHullThree x y))+
        C (z*w)*(X^k*(P*twoEndedHullThree x y)) := by
      rw [hull]
      simp only [pow_add,pow_one,map_add,map_mul]
      ring
    have ev := paid k small
    rw [form,map_add,map_sub,eval_add,eval_sub,←smul_eq_C_mul,←smul_eq_C_mul,
      map_smul,map_smul,eval_smul,eval_smul,smul_eq_mul,smul_eq_mul] at ev
    exact ev
  exact ⟨hankel_minor_zero_from_recurrence m (z+w) (z*w)
    (recurrence 0 (by decide)) (recurrence 1 (by decide)) (recurrence 2 (by decide)),
    hankel_minor_zero_from_recurrence m (z+w) (z*w)
    (recurrence 0 (by decide)) (recurrence 1 (by decide)) (recurrence 3 (by decide))⟩

def twoEndedUnitMonomial (x y : K) (k : ℕ) : K :=
  1/((k+4:ℕ):K)-(x+y)/((k+3:ℕ):K)+(x*y)/((k+2:ℕ):K)

private theorem moment_add (P Q : K[X]) (x y : K) (k : ℕ) :
    twoEndedHankelMoment (P+Q) x y k=
      twoEndedHankelMoment P x y k+twoEndedHankelMoment Q x y k := by
  simp only [twoEndedHankelMoment,add_mul,mul_add,map_add,eval_add]

private theorem moment_monomial (j k : ℕ) (a x y : K) :
    twoEndedHankelMoment (monomial j a) x y k=a*twoEndedUnitMonomial x y (k+j) := by
  have form : X^k*(monomial j a*twoEndedHullThree x y)=
    monomial (k+j+3) a-monomial (k+j+2) (a*(x+y))+monomial (k+j+1) (a*x*y) := by
    simp only [twoEndedHullThree,←C_mul_X_pow_eq_monomial,map_add,map_mul,pow_add,pow_one]
    ring
  rw [twoEndedHankelMoment,form,map_add,map_sub,eval_add,eval_sub]
  simp only [primitive_monomial,eval_monomial,one_pow,mul_one,twoEndedUnitMonomial]
  ring

theorem two_ended_quadratic_hankel_moment (x y : K) (k : ℕ) :
    twoEndedHankelMoment (twoEndedForwardQuadratic x) x y k =
      twoEndedUnitMonomial x y (k+2)-
        (6/5:K)*x*twoEndedUnitMonomial x y (k+1)+
        (3/10:K)*x^2*twoEndedUnitMonomial x y k := by
  simp only [twoEndedForwardQuadratic,moment_add,moment_monomial,one_mul,Nat.add_zero]
  ring

theorem two_ended_cubic_hankel_moment (x y u : K) (k : ℕ) :
    twoEndedHankelMoment (twoEndedForwardCubic x u) x y k =
      twoEndedUnitMonomial x y (k+3)+
        (u-(12/7:K)*x)*twoEndedUnitMonomial x y (k+2)+
        ((6/7:K)*x^2-(6/5:K)*x*u)*twoEndedUnitMonomial x y (k+1)+
        (-(4/35:K)*x^3+(3/10:K)*x^2*u)*twoEndedUnitMonomial x y k := by
  simp only [twoEndedForwardCubic,moment_add,moment_monomial,one_mul,Nat.add_zero]

#print axioms two_ended_five_dormant_hankel_minors
#print axioms two_ended_quadratic_hankel_moment
#print axioms two_ended_cubic_hankel_moment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
