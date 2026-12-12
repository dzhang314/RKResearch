module

public import RKCert.ReviewedNative.FiniteBranchSeparation
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-! Exact resultant floors from high-precision *finite* roots.
Keep both Sylvester dimensions fixed through reduction in K[t],
including when the leading coefficient of the first polynomial
has zero image. -/
namespace RKResearch.Certified.FiniteBranchSeparation
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

theorem fixed_padded_resultant_congr (P P' I : (K[X])[X]) (m n L : ℕ)
    (fit : C ((X:K[X])^L)∣P-P') :
    (X:K[X])^L∣P.resultant I m n-P'.resultant I m n := by
  let f : K[X]→+*AdjoinRoot ((X:K[X])^L) := AdjoinRoot.mk ((X:K[X])^L)
  have eq : P.map f=P'.map f := by
    ext j
    rw [coeff_map,coeff_map]
    apply (AdjoinRoot.mk_eq_mk (f:=(X:K[X])^L)).mpr
    simpa only [coeff_sub] using ((C_dvd_iff_dvd_coeff _ _).mp fit j)
  apply (AdjoinRoot.mk_eq_mk (f:=(X:K[X])^L)).mp
  change f (P.resultant I m n)=f (P'.resultant I m n)
  rw [←resultant_map_map,←resultant_map_map,eq]

/-- This degree bound uses the actual input cap m, not a
degree recalculated after passage to the quotient. -/
theorem fixed_padded_resultant_floor_of_finite_roots (P I : (K[X])[X]) (m n d L : ℕ)
    (r : Fin m→K[X]) (ord : Fin m→ℕ)
    (degP : P.natDegree≤m) (degI : I.natDegree≤n)
    (sep : (List.ofFn r).Pairwise (BoundedSeparation d))
    (roots : ∀ i,(X:K[X])^(L+(m-1)*d)∣P.eval (r i))
    (tails : ∀ i,(X:K[X])^(ord i)∣I.eval (r i)) (enough : L≤∑ i,ord i) :
    (X:K[X])^L∣P.resultant I m n := by
  classical
  let lin : Fin m→(K[X])[X] := fun i=>X-C (r i)
  let M : (K[X])[X] := ∏ i,lin i
  let P' : (K[X])[X] := C (P.coeff m)*M
  have monic (i : Fin m) : (lin i).Monic := monic_X_sub_C (r i)
  have Mdeg : M.natDegree=m := by
    have h := natDegree_prod_of_monic (f:=lin) (s:=Finset.univ) (fun i _=>monic i)
    simpa only [M,lin,natDegree_X_sub_C,Finset.sum_const,Nat.nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin,mul_one] using h
  have Mmonic : M.Monic := monic_prod_of_monic Finset.univ lin (fun i _=>monic i)
  have Mtop : M.coeff m=1 := by
    rw [←Mdeg,coeff_natDegree]
    exact Mmonic
  have P'deg : P'.natDegree≤m := (natDegree_C_mul_le (P.coeff m) M).trans_eq Mdeg
  have P'top : P'.coeff m=P.coeff m := by
    dsimp only [P']
    rw [coeff_C_mul,Mtop,mul_one]
  have comparisonDegree : (P-P').degree < (m : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ m).mpr
    intro j hj
    rw [coeff_sub]
    by_cases same : j=m
    · subst j
      rw [P'top,sub_self]
    · have h : m<j := lt_of_le_of_ne hj (Ne.symm same)
      rw [coeff_eq_zero_of_natDegree_lt (degP.trans_lt h),
        coeff_eq_zero_of_natDegree_lt (P'deg.trans_lt h),sub_zero]
  have P'zero (i : Fin m) : P'.eval (r i)=0 := by
    have z : M.eval (r i)=0 := by
      unfold M
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [lin,eval_sub,eval_X,eval_C,sub_self]
    dsimp only [P']
    rw [eval_mul,z,mul_zero]
  have fit : C ((X:K[X])^L)∣P-P' := by
    apply C_X_pow_dvd_of_bounded_separated_evals d L (List.ofFn r) (P-P') sep
    · simpa only [List.length_ofFn] using comparisonDegree
    · intro x hx
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
      rw [List.length_ofFn,eval_sub,P'zero,sub_zero]
      exact roots i
  have compare := fixed_padded_resultant_congr P P' I m n L fit
  have lead (i : Fin m) : (lin i).leadingCoeff=1 := monic i
  have live : (∏ i,(lin i).leadingCoeff)≠0 := by
    rw [show (∏ i, (lin i).leadingCoeff) = 1 by simp only [lead, Finset.prod_const_one]]
    exact one_ne_zero
  have product : M.resultant I m n=∏ i,I.eval (r i) := by
    have h := resultant_prod_left Finset.univ lin I n live degI
    change M.resultant I M.natDegree n=∏ i,(lin i).resultant I (lin i).natDegree n at h
    rw [Mdeg] at h
    simpa only [lin,natDegree_X_sub_C,resultant_X_sub_C_left I n _ degI] using h
  have all : (X:K[X])^(∑ i,ord i)∣∏ i,I.eval (r i) := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>tails i)
  have splitFloor : (X:K[X])^L∣P'.resultant I m n := by
    dsimp only [P']
    rw [resultant_C_mul_left,product]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (X:K[X]) enough) all) _
  simpa only [sub_add_cancel] using (dvd_add compare splitFloor)

end RKResearch.Certified.FiniteBranchSeparation
