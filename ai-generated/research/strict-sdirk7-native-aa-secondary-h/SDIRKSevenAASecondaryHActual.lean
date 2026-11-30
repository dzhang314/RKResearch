module

public import SDIRKSevenAASecondaryHMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K

private theorem pPow (w : K) (n : Nat) : powR w n=w^n := by
  induction n with
  | zero => simp [powR,numR]
  | succ j ih => simp [powR,ih,pow_succ']

set_option maxHeartbeats 3600000 in
theorem qValues_ring (s z : K) : qValues s z=aaSymQ s z := by
  funext j
  fin_cases j <;> norm_num [qValues,qCoeffs,aaSymQ,bihorner,horner,numR,List.foldr] <;> ring

/-- One exact, fraction-free reduction when the actual cubic vanishes. -/
theorem pStep_at_root (p : Fin 4→K) (w : K) (q : evalCoeffs p w=0)
    (t : Trio K) (c β : K) :
    pTriValue (pStep p t c β) w=p 3*w*pTriValue t w+β*c := by
  rw [evalCoeffs_cubic] at q
  simp only [pTriValue,pStep,subR,pPow]
  linear_combination -(t.r2)*q

/-- The running factor α is multiplied by q₃ once at each step;
nothing has been canceled when this theorem is proved. -/
theorem pReduce_at_root (p : Fin 4→K) (w : K) (q : evalCoeffs p w=0)
    (cs : List K) (t : Trio K) (α a : K) (start : pTriValue t w=α*a) :
    pTriValue (pReduce p t α cs) w=
      α*(p 3)^cs.length*cs.foldl (fun b c=>b*w+c) a := by
  induction cs generalizing t α a with
  | nil => simpa [pReduce] using start
  | cons c cs ih =>
    have e : pTriValue (pStep p t c (α*p 3)) w=(α*p 3)*(a*w+c) := by
      rw [pStep_at_root p w q,start]
      ring
    simp only [pReduce,List.length_cons,List.foldl_cons]
    rw [ih _ _ _ e,pow_succ]
    ring

private theorem reverse_horner (a : List K) (w t : K) :
    a.reverse.foldl (fun p c=>p*w+c) t=a.foldr (fun c p=>c+w*p) t := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,List.foldr_cons]
    ring

private def dTailTable : List (List (List Int)) :=
  [secondaryDCoeffs[9]!,secondaryDCoeffs[10]!,secondaryDCoeffs[11]!]

private theorem d_table_split : secondaryDCoeffs=secondaryDCoeffs.take 9++dTailTable := rfl

private theorem dLow_len (z s : K) : (dLow z s).length=9 := by
  rw [dLow,List.length_reverse,List.length_map,List.length_take]
  decide

private theorem d_horner_at_w (z s w : K) :
    (dLow z s).foldl (fun p c=>p*w+c) (pTriValue (dTop z s) w)=aaSecondaryD z s w := by
  rw [dLow,reverse_horner]
  simp only [List.foldr_map,Function.comp_def]
  have e : trihorner z s w secondaryDCoeffs=
      trihorner z s w (secondaryDCoeffs.take 9++dTailTable) :=
    congrArg (trihorner z s w) d_table_split
  change _=trihorner z s w secondaryDCoeffs
  rw [e]
  unfold trihorner
  rw [List.foldr_append]
  have top : pTriValue (dTop z s) w=
      dTailTable.foldr (fun row acc=>bihorner z s row+w*acc) (numR 0) := by
    simp only [pTriValue,dTop,dTailTable,pPow,List.foldr_cons,List.foldr_nil]
    norm_num [numR]
    ring
  rw [top]

theorem pPseudo_at_root (z s w : K) (q : evalCoeffs (qValues s z) w=0) :
    pTriValue (pPseudo z s) w=(qValues s z 3)^9*aaSecondaryD z s w := by
  have one : pTriValue (dTop z s) w=(numR 1:K)*pTriValue (dTop z s) w := by
    norm_num [numR]
  have h := pReduce_at_root (qValues s z) w q (dLow z s) (dTop z s)
    (numR 1) (pTriValue (dTop z s) w) one
  rw [dLow_len,d_horner_at_w] at h
  simpa only [pPseudo,numR,Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_one,Int.cast_one,one_mul] using h

theorem pTripleCoeffs_at_root (t : Trio K) (w : K) :
    evalCoeffs (pTripleCoeffs t) w=pTriValue t w := by
  rw [evalCoeffs_cubic]
  norm_num [pTripleCoeffs,pTriValue,pPow,numR]

def aaQLeader (z : K) : K := aaSymQ 0 z 3

theorem aaQLeader_exact (z : K) :
    aaQLeader z=z^6-42*z^5+630*z^4-4200*z^3+12600*z^2-15120*z+5040 := rfl

theorem qValues_leader (s z : K) : qValues s z 3=aaQLeader z := by
  rw [qValues_ring]
  rfl

theorem aa_H_zero_of_literal_receipts_of_leader_ne
    (dReceipt : secondaryCoeffPassed=true) (hReceipt : secondaryHPassed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) (leader : aaQLeader z≠0) :
    aaProjectionH z (u+v)=0 := by
  let s := u+v
  let w := u*v
  have q : evalCoeffs (qValues s z) w=0 := by rw [qValues_ring,aa_symQ_exact,point.Q]
  have d := actual_AA_secondaryD_zero_of_literal_coefficients dReceipt point
  have t : evalCoeffs (pTripleCoeffs (pPseudo z s)) w=0 := by
    rw [pTripleCoeffs_at_root,pPseudo_at_root z s w q]
    change (qValues s z 3)^9*aaSecondaryD z (u+v) (u*v)=0
    rw [d,mul_zero]
  have h : pHDet z s=0 := by
    unfold pHDet
    exact (primaryDet_ring _ _).trans (cubicBezoutDet_eq_zero_of_common_root _ _ w q t)
  rw [aa_secondary_pseudo_identity hReceipt,qValues_leader] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 19 leader))

/-- Exact secondary projection with the genuine degree drop retained. -/
theorem aa_actual_H_or_leader_zero_of_literal_receipts
    (dReceipt : secondaryCoeffPassed=true) (hReceipt : secondaryHPassed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) :
    aaQLeader z=0 ∨ aaProjectionH z (u+v)=0 := by
  by_cases h : aaQLeader z=0
  · exact Or.inl h
  · exact Or.inr (aa_H_zero_of_literal_receipts_of_leader_ne dReceipt hReceipt point h)

#print axioms pReduce_at_root
#print axioms aa_H_zero_of_literal_receipts_of_leader_ne
#print axioms aa_actual_H_or_leader_zero_of_literal_receipts

end
end RKResearch.Certified.MixedResidue.AAFour
end
