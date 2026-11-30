module
public import SDIRKSevenSingularResidueZ
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift TowerVector Polynomial
open MonicQuotient (Q root ev red)

noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 240000
set_option linter.unusedSectionVars false
local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R
local instance (front : Bool) : Fact (1<singularPrime front) := ⟨singular_prime_gt_one front⟩

theorem singularUnitCheck_read (front : Bool) (t : SingularUnitCertificate)
    (h : singularUnitPassed front t=true) :
    let Z := singularYRootR front*(t.leadInv:STopR front)
    let U := singularURootR front
    let r := singularGapRawData front
    let V := -singularHorner Z U r.const*singularZR front (singularZVecVal t.gapInv)
    ((singularScaleInt front:STopR front)*(t.leadInv:STopR front)=1) ∧
    singularHorner Z U r.lead*singularZR front (singularZVecVal t.gapInv)=1 ∧
    IsUnit (singularGuardTape front Z U V) ∧ IsUnit (singularGateTape front Z U V) := by
  intro Z U r V
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  letI : Arithmetic SingularZVec := singularZOps front
  let f := singularZMap front
  let z := singularYVal front*numR t.leadInv
  let u : SingularZVec := gConst (singularUVal (singularPrime front))
  let b := singularHorner z u r.lead
  let v := -singularHorner z u r.const*singularZVecVal t.gapInv
  simp only [singularUnitPassed,singularUnitInputs,Bool.and_eq_true] at h
  have zread : f.f z=Z := by
    change (singularZMap front).f (singularYVal front*numR t.leadInv)=_
    rw [ProgramMap.mul,ProgramMap.num,native_num]
    change singularZR front (singularYVal front)*(t.leadInv:STopR front)=Z
    rw [singularZMap_Y]
  have uread : f.f u=U := singularZMap_U front
  have vread : f.f v=V := by
    change f.f (-singularHorner z u r.const*singularZVecVal t.gapInv)=_
    rw [ProgramMap.mul,ProgramMap.neg,singularHorner_map,zread,uread]
  have ww := singularZIsOne_sound front _ h.1.1.1
  have bb := singularZIsOne_sound front _ h.1.1.2
  have gg := singularZIsOne_sound front _ h.1.2
  have ss := singularZIsOne_sound front _ h.2
  change f.f ((singularScaleInt front:SingularZVec)*numR t.leadInv)=1 at ww
  change f.f (singularHorner z u r.lead*singularZVecVal t.gapInv)=1 at bb
  change f.f (singularGuardTape front z u v*singularZVecVal t.guardInv)=1 at gg
  change f.f (singularGateTape front z u v*singularZVecVal t.squareInv)=1 at ss
  rw [ProgramMap.mul,ProgramMap.int,ProgramMap.num,native_num] at ww
  rw [ProgramMap.mul,singularHorner_map,zread,uread] at bb
  rw [ProgramMap.mul,singularGuardTape_map,zread,uread,vread] at gg
  rw [ProgramMap.mul,singularGateTape_map,zread,uread,vread] at ss
  exact ⟨ww,bb,isUnit_iff_exists_inv.mpr ⟨_,gg⟩,isUnit_iff_exists_inv.mpr ⟨_,ss⟩⟩

#print axioms singularUnitCheck_read
end
end RKResearch.Certified.MixedResidue.AAFour
end
