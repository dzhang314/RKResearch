module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified
open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

/-- If the first equation is affine in the defect, the one-variable
projection is nonzero whenever its squarefree trace has higher degree
than the nonzero possible linear coefficient. -/
theorem affine_pair_projection_ne_zero
    (l m a d f : K[X]) (ha : a ≠ 0) (degree : a.natDegree < l.natDegree)
    (coprime : IsCoprime l m) (squarefree : Squarefree l) :
    a^2*m-a*l*d-f*l^2 ≠ 0 := by
  intro gone
  have hd : l ∣ a^2*m := ⟨a*d+f*l, by linear_combination gone⟩
  have dp : l ∣ a^2 := coprime.dvd_of_dvd_mul_right hd
  exact not_dvd_of_natDegree_lt ha degree ((squarefree.dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp dp)

/-- The projection of a quadratic pair equation and its linear remainder
cannot vanish identically. The argument is over the given field, not
over a splitting field: a possible graph denominator divides a unit,
and its numerator divides both coprime traces. -/
theorem quadratic_pair_projection_ne_zero
    (l m a f r₀ r₁ : K[X]) (B : K) (nonzero : B≠0)
    (hl : l.natDegree=4) (hm : m.natDegree=3) (ha : a.natDegree≤2)
    (coprime : IsCoprime l m) (constant : r₀=C B*m-f*l) :
    C B*r₀^2-a*r₀*r₁-l*r₁^2≠0 := by
  classical
  let _ : GCDMonoid (K[X]) := EuclideanDomain.gcdMonoid (K[X])
  intro gone
  have lb : l≠0 := by intro h; rw [h, natDegree_zero] at hl; omega
  have mb : m≠0 := by intro h; rw [h, natDegree_zero] at hm; omega
  have cb : C B≠0 := Polynomial.C_ne_zero.mpr nonzero
  by_cases r1z : r₁=0
  · have rr : C B * r₀^2=0 := by simpa [r1z] using gone
    have r0z : r₀=0 := by
      by_contra h
      exact (pow_ne_zero 2 h) ((mul_eq_zero.mp rr).resolve_left cb)
    have dd : l ∣ C B*m := ⟨f, by linear_combination -constant+r0z⟩
    have z := natDegree_le_of_dvd dd (mul_ne_zero cb mb)
    rw [natDegree_mul cb mb, natDegree_C, zero_add, hl, hm] at z
    omega
  let g := GCDMonoid.gcd r₀ r₁
  let u := r₀/g
  let v := r₁/g
  have gn : g≠0 := gcd_ne_zero_of_right r1z
  have gu : g*u=r₀ := EuclideanDomain.mul_div_cancel' gn (gcd_dvd_left _ _)
  have gv : g*v=r₁ := EuclideanDomain.mul_div_cancel' gn (gcd_dvd_right _ _)
  have vn : v≠0 := by intro bad; rw [bad,mul_zero] at gv; exact r1z gv.symm
  have small : IsCoprime u v := isCoprime_div_gcd_div_gcd r1z
  have scaled : g^2*(C B*u^2-a*u*v-l*v^2)=0 := by
    calc
      g^2*(C B*u^2-a*u*v-l*v^2)=C B*r₀^2-a*r₀*r₁-l*r₁^2 := by
        rw [←gu, ←gv]
        ring
      _=0 := gone
  have cleared : C B*u^2-a*u*v-l*v^2=0 :=
    (mul_eq_zero.mp scaled).resolve_left (pow_ne_zero _ gn)
  have vB : v ∣ C B := (small.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
    ⟨a*u+l*v, by linear_combination cleared⟩
  have degV : v.natDegree=0 := by
    have e := natDegree_le_of_dvd vB cb
    rw [natDegree_C] at e
    omega
  have ul : u ∣ l := (small.pow_right (n:=2)).dvd_of_dvd_mul_right
    ⟨C B*u-a*v, by linear_combination -cleared⟩
  obtain ⟨c,hc⟩ := ul
  have um : u ∣ m := by
    have aux : u ∣ C B*m := ⟨g+f*c, by linear_combination -constant-gu+f*hc⟩
    obtain ⟨w,hw⟩ := aux
    refine ⟨C (B⁻¹)*w, ?_⟩
    calc
      m = C (B⁻¹)*(C B*m) := by
        rw [←mul_assoc, ←C_mul, inv_mul_cancel₀ nonzero, map_one, one_mul]
      _ = u*(C (B⁻¹)*w) := by rw [hw];ring
  obtain ⟨s,t,unit⟩ := coprime
  have u1 : u ∣ 1 := by
    rw [←unit]
    exact dvd_add ((show u∣l from ⟨c,hc⟩).mul_left s) (um.mul_left t)
  have degU : u.natDegree=0 :=
    natDegree_eq_of_degree_eq_some (degree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr u1))
  have side : (C B*u^2-a*u*v).natDegree≤2 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,degU]; decide)
    · exact (natDegree_mul_le).trans (by
        have h := natDegree_mul_le (p:=a) (q:=u)
        rw [degU] at h
        rw [degV]
        omega)
  have grow : C B*u^2-a*u*v=l*v^2 := by linear_combination cleared
  rw [grow, natDegree_mul lb (pow_ne_zero _ vn), natDegree_pow, hl, degV] at side
  omega

/-- A common pair gives a clock root without dividing by a remainder
coefficient or by an evaluated discriminant. -/
theorem quadratic_pair_projection_eval
    (l a r₀ r₁ : K[X]) (B t z : K)
    (curve : l.eval t-a.eval t*z-B*z^2=0)
    (linear : r₀.eval t+r₁.eval t*z=0) :
    (C B*r₀^2-a*r₀*r₁-l*r₁^2).eval t=0 := by
  simp only [eval_sub,eval_mul,eval_pow,eval_C]
  linear_combination -(r₁.eval t)^2*curve +
    (B*(r₀.eval t-r₁.eval t*z)-a.eval t*r₁.eval t)*linear

/-- Two vanishing remainder coefficients pay multiplicity two without
separability, even for a clock at the origin. -/
theorem quadratic_pair_projection_double
    (l a r₀ r₁ : K[X]) (B t : K) (h₀ : r₀.eval t=0) (h₁ : r₁.eval t=0) :
    (X-C t)^2 ∣ C B*r₀^2-a*r₀*r₁-l*r₁^2 := by
  obtain ⟨v₀,hv₀⟩ := dvd_iff_isRoot.mpr h₀
  obtain ⟨v₁,hv₁⟩ := dvd_iff_isRoot.mpr h₁
  refine ⟨C B*v₀^2-a*v₀*v₁-l*v₁^2,?_⟩
  rw [hv₀,hv₁]
  ring

end RKResearch.Certified
