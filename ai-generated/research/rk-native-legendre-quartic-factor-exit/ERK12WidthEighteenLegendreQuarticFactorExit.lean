module

public import ERK12WidthEighteenRealGaussQuarticPrimitive
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A quartic factor of shifted Legendre six has a nonzero primitive at any root -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial RKCert.Endpoint
open scoped Classical

noncomputable section

private theorem hull_dvd {T : Finset ℝ} {R : ℝ[X]}
    (roots : ∀ a∈T,R.eval a=0) : nodalHull T∣R := by
  unfold nodalHull
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ ne
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit
  · intro x hx
    exact dvd_iff_isRoot.mpr (roots x hx)

/-- Any actual factorization by degree at most four and degree at
most two realizes the quartic as one of the checked four-root
hulls, up to a nonzero scalar. -/
theorem real_legendre_six_quartic_factor_primitive
    {R Q : ℝ[X]} (rd : R.natDegree≤4) (qd : Q.natDegree≤2)
    (factor : minimumLegendreSix ℝ=R*Q) {x : ℝ}
    (target : (minimumLegendreSix ℝ).eval x=0) :
    (primitive (X*R)).eval x≠0 := by
  obtain ⟨z,increasing,_,grid⟩ := real_shifted_legendre_six_exact_boxes
  let G : Finset ℝ := Finset.univ.image z
  let T := G.filter (fun a=>R.eval a=0)
  let S := G.filter (fun a=>Q.eval a=0)
  have G6 : G.card=6 := by
    change (Finset.univ.image z).card=6
    rw [Finset.card_image_of_injective _ increasing.injective,Finset.card_univ,Fintype.card_fin]
  have root (a : ℝ) (ha : a∈G) : (minimumLegendreSix ℝ).eval a=0 := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp ha
    exact (grid a).mpr ⟨i,e⟩
  have Ln := minimum_legendre_six_nonzero (K:=ℝ)
  have rn : R≠0 := by intro h; exact Ln (by rw [factor,h,zero_mul])
  have qn : Q≠0 := by intro h; exact Ln (by rw [factor,h,mul_zero])
  have rCap : T.card≤R.natDegree := by
    by_contra! few
    exact rn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R T
      (fun a ha=>(Finset.mem_filter.mp ha).2) few)
  have qCap : S.card≤Q.natDegree := by
    by_contra! few
    exact qn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q S
      (fun a ha=>(Finset.mem_filter.mp ha).2) few)
  have split : G⊆T∪S := by
    intro a ha
    have eq := root a ha
    rw [factor,eval_mul] at eq
    rcases mul_eq_zero.mp eq with l|r
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha,l⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha,r⟩))
  have sum : G.card≤T.card+S.card := (Finset.card_le_card split).trans
    (Finset.card_union_le T S)
  have t4 : T.card=4 := by omega
  have r4 : R.natDegree=4 := by omega
  obtain ⟨V,e⟩ := hull_dvd (T:=T) (R:=R)
    (fun a ha=>(Finset.mem_filter.mp ha).2)
  have vn : V≠0 := by intro h; exact rn (by rw [e,h,mul_zero])
  have d : V.natDegree≤0 := by
    have d := congrArg Polynomial.natDegree e
    rw [natDegree_mul (monic_nodalHull T).ne_zero vn,natDegree_nodalHull,t4,r4] at d
    omega
  have cV := eq_C_of_natDegree_le_zero d
  have sn : V.coeff 0≠0 := by
    intro h
    exact vn (by rw [cV,h,map_zero])
  have rShape : R=nodalHull T*C (V.coeff 0) :=
    e.trans (congrArg (fun F : ℝ[X]=>nodalHull T*F) cV)
  have scale : X*R=C (V.coeff 0)*(X*nodalHull T) := by rw [rShape]; ring
  rw [scale,←smul_eq_C_mul,map_smul,eval_smul,smul_eq_mul]
  exact mul_ne_zero sn (real_legendre_six_quartic_primitive T x t4
    (fun a ha=>root a (Finset.mem_filter.mp ha).1) target)

#print axioms real_legendre_six_quartic_factor_primitive

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
