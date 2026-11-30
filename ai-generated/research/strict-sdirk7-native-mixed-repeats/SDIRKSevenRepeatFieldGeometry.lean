module

public import SDIRKSevenRepeatGeometry
public import SDIRKSevenConcreteAnchorSemantics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact field meanings of the pure physical repeat tests -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open Polynomial
open RKResearch.Certified.MixedResidue

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

local instance : Arithmetic K := fieldOps K

private theorem field_bank_pair_mem (i j : Fin 6) (h : i<j) : (i,j)∈bankPairs :=
  (by decide : ∀ i j : Fin 6, i<j → (i,j)∈bankPairs) i j h

omit [CharZero K] in
/-- The exact nonzero product forces all six fixed clock values to be
different. This identifies unchanged fixed sites before a head is tested. -/
theorem fixedReads_injective_of_sep (f : Fin 6 → K) (h : repeatSep f ≠ 0) : Function.Injective f := by
  have zero_of_mem (l : List K) (hz : (0:K)∈l) : rProduct l=0 := by
    induction l with
    | nil => simp at hz
    | cons b l ih =>
      rcases List.mem_cons.mp hz with hb|ht
      · subst b; simp [rProduct]
      · change b*rProduct l=0
        rw [ih ht,mul_zero]
  intro i j eq
  by_contra ne
  have ord : ∀ (p q : Fin 6),p<q → f p=f q → False := by
    intro p q pq e
    apply h
    apply zero_of_mem
    exact List.mem_map.mpr ⟨(p,q),field_bank_pair_mem p q pq,by rw [subR_field,e,sub_self]⟩
  rcases lt_or_gt_of_ne ne with hlt|hgt
  · exact ord _ _ hlt eq
  · exact ord _ _ hgt eq.symm

omit [CharZero K] in
theorem fixedReads_eq_pure (z v a c : K) : fixedReads z v a c=pureFixed z v a c := by
  funext i
  fin_cases i <;> norm_num [fixedReads,pureFixed,repeatRearModel]

omit [CharZero K] in
private theorem repeatComp_pure (f : Fin 6→K) (j : Fin 6) :
    repeatComp f j=pureRepeatComp f j := by
  simp [repeatComp,pureRepeatComp]

omit [CharZero K] in
private theorem repeatKap_pure (f : Fin 6→K) (j : Fin 6) :
    repeatKap f j=pureRepeatKap f j := by
  simp [repeatKap,pureRepeatKap,repeatComp_pure]

omit [CharZero K] in
private theorem repeatWk_pure (z : K) (f : Fin 6→K) :
    repeatWk z f=pureRepeatWk (uniformMean z) f := by
  rw [repeatWk,meanNodal,meanFrom_field,polynomial_nodalCoeffs]
  simp only [pureRepeatWk,repeatPoly,List.map_map,Function.comp_def]

omit [CharZero K] in
private theorem repeatCardinal_pure (z : K) (f : Fin 6→K) (k : K) (i : Fin 6) :
    repeatCardinal z f k i=pureRepeatCardinal (uniformMean z) f k i := by
  rw [repeatCardinal,meanNodal,meanFrom_field,polynomial_nodalCoeffs]
  simp only [pureRepeatCardinal,repeatPoly,List.map_cons,List.prod_cons,List.map_map,Function.comp_def]

omit [CharZero K] in
private theorem repeatU_pure (z : K) (f : Fin 6→K) (j i : Fin 6) :
    repeatU z f j i=pureRepeatU (uniformMean z) f j i := by
  simp [repeatU,pureRepeatU,repeatComp_pure,repeatKap_pure,
    repeatWk_pure,repeatCardinal_pure]

omit [CharZero K] in
private theorem repeatV_pure (z v : K) (f : Fin 6→K) (j i : Fin 6) :
    repeatV z v f j i=pureRepeatV (uniformMean z) (arithmeticH v) z f j i := by
  simp only [repeatV,pureRepeatV,repeatComp_pure,repeatCardinal_pure,seedAt,samples,
    powR_field,subR_field,divR_field,numR_field,Nat.cast_one,Nat.cast_ofNat,arithmeticH]
  ring

omit [CharZero K] in
theorem repeatDet_pure (z v : K) (f : Fin 6→K) (j : Fin 6) :
    repeatDet z v f j=pureRepeatDet (uniformMean z) (arithmeticH v) z f j := by
  simp [repeatDet,pureRepeatDet,repeatU_pure,repeatV_pure]

#print axioms fixedReads_eq_pure
#print axioms repeatDet_pure

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
