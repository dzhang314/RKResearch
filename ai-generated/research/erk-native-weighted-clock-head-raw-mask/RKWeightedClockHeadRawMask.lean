module

public import RKCert.ReviewedNative.ClockHeadFibers
public import RKCert.ReviewedNative.WeightedClockBand
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # A short weighted clock window fixes the raw mask of a pure head -/
namespace RKResearch.Certified.Graded.HeadFiber
open RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock Polynomial

noncomputable section
variable {K : Type*} [Field K] {s m r : ℕ}
variable {c b w ell : Fin s→K} {U : Submodule K (Fin s→K)}

private theorem weighted_eval_zero_from_degree {P : K[X]}
    (degree : P.degree < ((weightedSites c ell).card:WithBot ℕ))
    (h : weightedEval c ell P=0) : P=0 := by
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (weightedSites c ell) degree
  intro y hy
  obtain ⟨i,nz,atY⟩ := mem_weightedSites.mp hy
  have e := congrFun h i
  simp only [weightedEval_apply,atY,Pi.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_right nz

/-- The weighted head profile has degree at most the bandwidth
minus the number of paid clock marks. Only one more distinct
active clock than the bandwidth is needed. -/
theorem weighted_clock_head_profile
    (rp : 0<r) (many : m < (weightedSites c ell).card)
    (paid : ∀ a < r, b*((diag c^a) w)∈weightedBand c ell m) :
    ∃ P : K[X], weightedEval c ell P=b*w ∧ (P=0 ∨ P.natDegree+r≤m) := by
  have base : b*w∈weightedBand c ell m := by
    simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply] using paid 0 rp
  obtain ⟨P,pd,read⟩ := mem_weightedBand.mp base
  refine ⟨P,read,?_⟩
  by_cases p0 : P=0
  · exact Or.inl p0
  right
  have powNZ (a : ℕ) : X^a*P≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) p0
  have powDeg (a : ℕ) : (X^a*P).natDegree=a+P.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) p0,natDegree_X_pow]
  have whole (a : ℕ) : weightedEval c ell (X^a*P)=b*((diag c^a) w) := by
    funext i
    have e := congrFun read i
    simp only [weightedEval_apply,Pi.mul_apply] at e
    simp only [weightedEval_apply,eval_mul,eval_pow,eval_X,Pi.mul_apply,clock_power_value]
    linear_combination (c i)^a*e
  have cover : (m:WithBot ℕ)<((weightedSites c ell).card:WithBot ℕ) := by exact_mod_cast many
  have fit (a : ℕ) (aR : a<r) : (X^a*P).degree < (m:WithBot ℕ) := by
    induction a with
    | zero => simpa only [pow_zero,one_mul] using pd
    | succ a ih =>
      obtain ⟨Q,qd,qval⟩ := mem_weightedBand.mp (paid (a+1) aR)
      have prev := (natDegree_lt_iff_degree_lt (powNZ a)).mpr (ih (by omega))
      have next : (X^(a+1)*P).degree ≤ (m:WithBot ℕ) := by
        apply degree_le_natDegree.trans
        have nd : (X^(a+1)*P).natDegree≤m := by rw [powDeg] at prev ⊢; omega
        exact_mod_cast nd
      have diff : weightedEval c ell (X^(a+1)*P-Q)=0 := by
        rw [map_sub,whole,qval,sub_self]
      have eq0 := weighted_eval_zero_from_degree
        ((degree_sub_le _ _).trans_lt (max_lt (next.trans_lt cover) (qd.trans cover))) diff
      rw [sub_eq_zero.mp eq0]
      exact qd
  have d := (natDegree_lt_iff_degree_lt (powNZ (r-1))).mpr (fit (r-1) (by omega))
  rw [powDeg] at d
  omega

/-- With one further pure clock mark, its raw mask is either the
whole pure head chart or exactly the original raw invariant core.
The argument is purely finite and does not assume signs, density,
or a pointwise nonvanishing tableau weight. -/
theorem weighted_clock_head_raw_dichotomy
    (rp : 0<r) (many : m < (weightedSites c ell).card)
    (core : U≤(diag b).ker)
    (paid : ∀ a < r, b*((diag c^a) w)∈weightedBand c ell m) :
    chain (diag c) U w (r+1)≤(diag b).ker ∨
      chain (diag c) U w (r+1) ⊓ (diag b).ker=U := by
  obtain ⟨P,read,degree⟩ := weighted_clock_head_profile rp many paid
  by_cases p0 : P=0
  · left
    have w0 : b*w=0 := by rw [←read,p0,map_zero]
    intro v hv
    obtain ⟨u,hu,Q,_,expr⟩ := exists_poly hv
    apply LinearMap.mem_ker.mpr
    funext i
    have first := congrFun (LinearMap.mem_ker.mp (core hu)) i
    have second := congrFun w0 i
    simp only [diag_apply,Pi.mul_apply,Pi.zero_apply] at first second
    simp only [diag_apply,expr,Pi.add_apply,weightedEval_apply,Pi.zero_apply]
    linear_combination first+Q.eval (c i)*second
  · right
    have pd := degree.resolve_left p0
    apply le_antisymm
    · intro v hv
      obtain ⟨vHead,vRaw⟩ := Submodule.mem_inf.mp hv
      obtain ⟨u,hu,Q,qd,expr⟩ := exists_poly vHead
      have qz : Q=0 := by
        by_contra qn
        have dQ := (natDegree_lt_iff_degree_lt qn).mpr qd
        have prodNZ : P*Q≠0 := mul_ne_zero p0 qn
        have prodDegree : (P*Q).degree < ((weightedSites c ell).card:WithBot ℕ) := by
          apply (natDegree_lt_iff_degree_lt prodNZ).mp
          rw [natDegree_mul p0 qn]
          omega
        have val0 : weightedEval c ell (P*Q)=0 := by
          funext i
          have u0 := congrFun (LinearMap.mem_ker.mp (core hu)) i
          have v0 := congrFun (LinearMap.mem_ker.mp vRaw) i
          have wi := congrFun read i
          simp only [diag_apply,Pi.zero_apply] at u0
          simp only [diag_apply,expr,Pi.add_apply,weightedEval_apply,Pi.zero_apply] at v0
          simp only [weightedEval_apply,Pi.mul_apply] at wi
          simp only [weightedEval_apply,eval_mul,Pi.zero_apply]
          linear_combination v0-u0+Q.eval (c i)*wi
        exact prodNZ (weighted_eval_zero_from_degree prodDegree val0)
      rw [expr,qz,map_zero,add_zero]
      exact hu
    · exact le_inf ((clock_chain_le_iff (T:=diag c) (U:=U) (w:=w) (r+1)).mp le_rfl).1 core

#print axioms weighted_clock_head_profile
#print axioms weighted_clock_head_raw_dichotomy

end
end RKResearch.Certified.Graded.HeadFiber
