module
public import SDIRKSevenSingularLinearProgram
public import SDIRKSevenCausalPseudoSound
public import SDIRKSevenSimpleGhostSound
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

/-- The single specialized degree-one actual read is paid without
assuming any leading coefficient in either pseudo-division. This
does not assert nonvanishing of the resulting leader. -/
theorem singularLinearContact_of_tail_check {front : Bool} (c : singularLinearTailCheck front=true)
    {z u v : K} (hu : arithmeticKappa u=0)
    (q : causalQ z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0)
    (p : causalP z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0) :
    let f := ghostVRead u hu
    let D := coeffListMap f z
    D.f (singularLinearConst front)+v*D.f (singularLinearLead front)=0 := by
  intro f D
  let g := coeffListMap D v
  let zz : SingularV := [[numR 0,numR 1]]
  let uu : SingularV := [[ghostVRoot]]
  let vv : SingularV := [[],[numR 1]]
  have rz : g.f zz=z := (ghostListRead_const D v _).trans (ghostListRead_root f z)
  have ru : g.f uu=u := (ghostListRead_const D v _).trans
    ((ghostListRead_const f z _).trans (ghostVRead_root u hu))
  have rr : g.f vv=v := by
    have one : D.f [numR 1]=1 := by
      change coeffEval f.f z [numR 1]=1
      simp [coeffEval,ProgramMap.num,native_num]
    change D.f []+v*(D.f [numR 1]+v*0)=v
    rw [show D.f []=0 from rfl,one]
    ring
  let H := if front then ghostBank false uu else simpleZBank
  let B := ghostBank false vv
  let HH := causalPhaseCoeffs u front
  let BB := arithmeticCoeffs v
  have hr (i : Fin 3) : g.f (H i)=2*HH i := by
    have e := simpleFrontBank_read g front uu i
    rw [ru] at e
    exact e
  have br (i : Fin 3) : g.f (B i)=2*BB i := by
    have e := ghostBank_read g false vv i
    simpa only [rr,ghostBankGap,ghostBankScale,Bool.false_eq_true,↓reduceIte] using e
  have q0 : g.f (singularLinearTapes front).1=0 := by
    change g.f (ghostPairTapeQ zz H B)=0
    rw [ghostPairTapeQ_read g zz H B 2 2 HH BB hr br,rz,q,mul_zero]
  have p0 : g.f (singularLinearTapes front).2=0 := by
    change g.f (ghostPairTapeP zz H B)=0
    rw [ghostPairTapeP_read g zz H B 2 2 HH BB hr br,rz,p,mul_zero]
  let Q := (singularLinearTapes front).1
  let P := (singularLinearTapes front).2
  have p2 : coeffEval D.f v (causalFixedPseudoRemainder P Q 9 3)=0 :=
    causalFixedPseudoRemainder_zero D v P Q 9 3 p0 q0
  have p1 : coeffEval D.f v (singularLinearRaw front)=0 :=
    causalFixedPseudoRemainder_zero D v Q _ 3 2 q0 p2
  let W := singularLinearRaw front
  have htail : coeffEval D.f v (W.drop 2)=0 :=
    coeffEval_of_zero D.f v _ _ c (fun r e=>
      coeffEval_of_zero f.f z r _ e (ghostVRead_zero u hu))
  have hz : coeffEval D.f v W=D.f (W[0]?.getD [])+v*D.f (W[1]?.getD []) := by
    -- Reconstruct just the low two coefficients; implementation
    -- permits trailing zero columns and uses no division.
    have e := coeffEval_append_shift D.f v (W.take 2) (W.drop 2)
    rw [List.take_append_drop,htail,mul_zero,add_zero] at e
    rw [e,coeffEval_fin_getD D.f [] rfl v (W.take 2) 2 (List.length_take_le _ _)]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    norm_num [List.getElem?_take]
    ring
  exact hz.symm.trans p1

end
end RKResearch.Certified.MixedResidue.AAFour

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic K := ringArith K
local instance : Arithmetic GhostV := ghostVArith
local instance (R : Type*) [Arithmetic R] : Arithmetic (List R) := listArith R

theorem actual_singular_linear_gap_contact_of_replay
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (front : Bool) (fg : FrontTapGuard γ A front) (rg : RearTapGuard γ A b true)
    (ku : arithmeticKappa (frontFirstGap γ A)=0) (w : singularLinearTailCheck front=true) :
    let f := ghostVRead (frontFirstGap γ A) ku
    let D := coeffListMap f γ⁻¹
    D.f (singularLinearConst front)+rearFirstGap γ A*D.f (singularLinearLead front)=0 := by
  have h := actual_causal_QP ho ha hd hγ front true fg rg
  rw [A_causal_coeffs] at h
  exact singularLinearContact_of_tail_check w ku h.1 h.2

#print axioms actual_singular_linear_gap_contact_of_replay
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
