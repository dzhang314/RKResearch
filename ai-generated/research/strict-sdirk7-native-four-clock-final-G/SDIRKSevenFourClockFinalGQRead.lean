module
public import SDIRKSevenFourClockFinalGContacts
public import SDIRKSevenCausalPseudoSound
public import SDIRKSevenFourClockGZSound
public import SDIRKSevenSingularSquareMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector
open scoped BigOperators Matrix

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
variable {K : Type} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GVVec := fourGVOps
local instance : Arithmetic GZVec := fourGZOps
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

theorem fourGActualQP_zero {z u v : K} (j : rearGhostCubic v=0) (d : fourClockD z v=0)
    (hQ : causalQ z (arithmeticCoeffs u) (ghostCausalCoeffs v)=0)
    (hP : causalP z (arithmeticCoeffs u) (ghostCausalCoeffs v)=0) :
    let f := fourGZRead z v j d
    let g := coeffListMap f u
    g.f fourGPolys.1=0 ∧ g.f fourGPolys.2=0 := by
  intro f g
  let y : List GZVec := [fourGZRoot]
  let l : List GZVec := (-8:Int)
  let r : List GZVec := [numR 0,numR 1]
  let s : List GZVec := [gConst fourGVRoot]
  have yr : g.f y=(-8:K)*z := (ghostListRead_const f u _).trans (fourGZRead_scaling_root z v j d)
  have lr : g.f l=(-8:K) := (g.int (-8)).trans (by norm_num)
  have rr : g.f r=u := ghostListRead_root f u
  have sr : g.f s=v := (ghostListRead_const f u _).trans (fourGZRead_reg_v z v j d)
  have pair := fourGPairTape_read g y l r s (z:=z) (by rw [yr,lr])
  rw [rr,sr] at pair
  let hf : Fin 3→K := ghostBank false u
  let kf : Fin 3→K := simpleGBank v
  let I := ringProgram (RingHom.id K)
  have lh (i : Fin 3) : I.f (hf i)=2*arithmeticCoeffs u i := by
    have e := ghostBank_read I false u i
    simpa only [show I.f u=u from rfl,ghostBankScale,ghostBankGap,Bool.false_eq_true,↓reduceIte] using e
  have lk (i : Fin 3) : I.f (kf i)=2*ghostCausalCoeffs v i := simpleRearBank_read I true v i
  have hq := ghostPairTapeQ_read I z hf kf 2 2 _ _ lh lk
  have hp := ghostPairTapeP_read I z hf kf 2 2 _ _ lh lk
  change ghostPairTapeQ z hf kf=5040*36*(2*2)*causalQ z (arithmeticCoeffs u) (ghostCausalCoeffs v) at hq
  change ghostPairTapeP z hf kf=5040^3*36*(2*2)^3*causalP z (arithmeticCoeffs u) (ghostCausalCoeffs v) at hp
  have polys : fourGPolys=fourGPairTape y l r s := rfl
  have mq : g.f (fourGPairTape y l r s).1=0 := pair.1.trans (by rw [hq,hQ,mul_zero,mul_zero])
  have mp : g.f (fourGPairTape y l r s).2=0 := pair.2.trans (by rw [hp,hP,mul_zero,mul_zero])
  have qread : g.f (fourGPolys.1)=0 := by
    rw [polys]
    exact mq
  have pread : g.f (fourGPolys.2)=0 := by
    rw [polys]
    exact mp
  exact ⟨qread,pread⟩

end
end RKResearch.Certified.MixedResidue.AAFour
end
