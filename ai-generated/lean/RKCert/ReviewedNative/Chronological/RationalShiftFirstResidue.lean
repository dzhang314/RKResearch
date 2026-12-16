module

public import RKCert.ReviewedNative.Chronological.RationalInfinityResidue
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The first residue of a translated integer power at infinity -/

namespace RKResearch.Certified.Graded.Chronological

variable {K : Type*} [Field K]

private theorem reg_product {f g : RatFunc K} (hf : f.intDegree≤0) (hg : g.intDegree≤0) :
    (f*g).intDegree≤0 := by
  simpa only [add_zero] using rational_intDegree_mul_le_of_nonneg
    (by decide : 0≤(0:ℤ)+0) hf hg

private theorem one_residue : infinityResidue (1 : RatFunc K)=1 := by
  simpa only [map_one] using infinityResidue_const (1 : K)

private theorem power_first_residue (r : RatFunc K) (a : K)
    (rReg : r.intDegree≤0) (rOne : infinityResidue r=1)
    (diffReg : ((RatFunc.X : RatFunc K)*(r-1)).intDegree≤0)
    (diff : infinityResidue ((RatFunc.X : RatFunc K)*(r-1))=a) (n : ℕ) :
    (r^n).intDegree≤0 ∧ infinityResidue (r^n)=1 ∧
      ((RatFunc.X : RatFunc K)*(r^n-1)).intDegree≤0 ∧
      infinityResidue ((RatFunc.X : RatFunc K)*(r^n-1))=(n:K)*a := by
  induction n with
  | zero =>
      simp only [pow_zero,RatFunc.intDegree_one,le_rfl,one_residue,sub_self,mul_zero,
        RatFunc.intDegree_zero,Nat.cast_zero,zero_mul,
        infinityResidue_eq_zero_of_below (Or.inl rfl : rationalGrowthBelow (0 : RatFunc K) 0),and_self]
  | succ n ih =>
      obtain ⟨reg,res,deltaReg,delta⟩ := ih
      have step : (RatFunc.X : RatFunc K)*(r^(n+1)-1) =
          ((RatFunc.X : RatFunc K)*(r-1))*r^n+(RatFunc.X : RatFunc K)*(r^n-1) := by
        rw [pow_succ]
        ring
      have product := reg_product diffReg reg
      refine ⟨?_,?_,?_,?_⟩
      · rw [pow_succ]
        exact reg_product reg rReg
      · rw [pow_succ,infinityResidue_mul reg rReg,res,rOne,one_mul]
      · rw [step]
        exact rational_intDegree_add_le_of_nonneg le_rfl product deltaReg
      · rw [step,infinityResidue_add product deltaReg,infinityResidue_mul diffReg reg,
          diff,res,delta,mul_one]
        simp only [Nat.cast_succ]
        ring

/-- For every signed growth grade d the relative translation of
X^d has constant residue 1 and first residue d·a. The latter is
expressed without Laurent series as the residue of
X·((σ(X)/X)^d−1). This includes arbitrarily negative d. -/
theorem parameterShift_power_ratio_first_residue (a : K) (d : ℤ) :
    let x : RatFunc K := RatFunc.X
    let r := parameterShift a x / x
    (r^d).intDegree≤0 ∧ infinityResidue (r^d)=1 ∧
      (x*(r^d-1)).intDegree≤0 ∧ infinityResidue (x*(r^d-1))=(d:K)*a := by
  intro x r
  have xnz : x≠0 := RatFunc.X_ne_zero
  have shnz : parameterShift a x≠0 := by
    intro z
    apply xnz
    apply (parameterShift a).injective
    rw [z,map_zero]
  have rnz : r≠0 := div_ne_zero shnz xnz
  have deg : r.intDegree=0 := by
    change (parameterShift a x/x).intDegree=0
    rw [RatFunc.intDegree_div shnz xnz,parameterShift_intDegree,sub_self]
  have first : x*(r-1)=RatFunc.C a := by
    have eq : r=(x+RatFunc.C a)/x := by
      change parameterShift a RatFunc.X/RatFunc.X=_
      rw [parameterShift_X,RatFunc.algebraMap_eq_C]
    rw [mul_sub,eq,mul_comm x,div_mul_cancel₀ _ xnz,mul_one,add_sub_cancel_left]
  have below : rationalGrowthBelow (r-1) 0 := by
    by_cases h : r-1=0
    · exact Or.inl h
    · have e := RatFunc.intDegree_mul xnz h
      rw [first,RatFunc.intDegree_C,show x.intDegree=1 from RatFunc.intDegree_X] at e
      exact Or.inr (by omega)
  have res : infinityResidue r=1 :=
    (infinityResidue_eq_of_below_sub deg.le (by rw [RatFunc.intDegree_one]) below).trans one_residue
  have dReg : (x*(r-1)).intDegree≤0 := by rw [first,RatFunc.intDegree_C]
  have dRes : infinityResidue (x*(r-1))=a := by rw [first,infinityResidue_const]
  cases d with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast] using
      power_first_residue r a deg.le res dReg dRes n
  | negSucc n =>
    have invReg : (r⁻¹).intDegree≤0 := by rw [RatFunc.intDegree_inv,deg,neg_zero]
    have invRes : infinityResidue (r⁻¹)=1 := by
      have e := infinityResidue_mul deg.le invReg
      rw [mul_inv_cancel₀ rnz,one_residue,res,one_mul] at e
      exact e.symm
    have invStep : x*(r⁻¹-1)=RatFunc.C (-a)*r⁻¹ := by
      have eq : r⁻¹-1=-(r-1)*r⁻¹ := by
        rw [neg_mul,sub_mul,mul_inv_cancel₀ rnz,one_mul,neg_sub]
      rw [eq,← mul_assoc,mul_neg,first,map_neg]
    have invDReg : (x*(r⁻¹-1)).intDegree≤0 := by
      rw [invStep]
      exact reg_product (by rw [RatFunc.intDegree_C]) invReg
    have invDRes : infinityResidue (x*(r⁻¹-1))=-a := by
      rw [invStep,infinityResidue_mul (by rw [RatFunc.intDegree_C]) invReg,
        infinityResidue_const,invRes,mul_one]
    have cast : ((n+1:ℕ):ℤ)=(n:ℤ)+1 := by
      simp only [Nat.cast_add,Nat.cast_one]
    have neg : r^(Int.negSucc n)= (r⁻¹)^(n+1) := by
      rw [Int.negSucc_eq,← cast,zpow_neg,zpow_natCast,inv_pow]
    rw [neg]
    have coeff : (Int.negSucc n : K)*a=((n+1:ℕ):K)*(-a) := by
      rw [Int.negSucc_eq,← cast,Int.cast_neg,Int.cast_natCast,neg_mul,mul_neg]
    rw [coeff]
    exact power_first_residue r⁻¹ (-a) invReg invRes invDReg invDRes (n+1)

end RKResearch.Certified.Graded.Chronological
