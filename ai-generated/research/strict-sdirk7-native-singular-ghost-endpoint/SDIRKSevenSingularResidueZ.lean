module
public import SDIRKSevenSingularResidueBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift TowerVector Polynomial
open MonicQuotient (Q root ev red)

noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R
local instance (front : Bool) : Fact (1<singularPrime front) := ⟨singular_prime_gt_one front⟩

theorem singularYRel_top (front : Bool) :
    ure (singularUR front) (singularYRootR front) (singularYRel front).val=(singularYRootR front)^30 := by
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  let f := singularUMap front
  let e := (STopBaseUp front).comp (SBottomRed front)
  let y := singularYRootR front
  have mz : e (root singularKappaInt)=singularURootR front := by
    simp [e,SBottomRed,MonicQuotient.red_root]
  have h : (SP front).eval₂ e y=0 := by
    rw [←eval₂_map,MonicQuotient.eval₂_root,MonicQuotient.mk_self]
  change (singularYPoly front (root singularKappaInt)).eval₂ e y=0 at h
  unfold singularYPoly at h
  rw [eval₂_sub,eval₂_X_pow,polyList_eval] at h
  have e1 := sub_eq_zero.mp h
  have s_map {S : Type} (s : S→STopR front) (a : List S) :
      ure s y a=ure id y (a.map s) := by
    simpa only [id_eq] using (ure_map_comp s id y a).symm
  change ure (singularUR front) y (singularYRel front).val=y^30
  rw [s_map (singularUR front) (singularYRel front).val]
  change ure id y ((scaledSide (singularScaleInt front:SingularUVec)
    ((singularDegree30Low front).map (fun a=>horner (singularUVal (singularPrime front)) (a.take 2)))).map f.f)=y^30
  rw [scaledSide_map f,ProgramMap.int]
  simp only [List.map_map,Function.comp_def,ProgramMap.horner_map,show f.f (singularUVal (singularPrime front))=
      singularURootR front from singularUMap_val front]
  rw [e1,s_map e]
  let a := (singularDegree30Low front).map (fun c=>horner (root singularKappaInt) (c.take 2))
  have pm := scaledSide_map (ringProgram e) (singularScaleInt front:SBottom) a
  change (scaledSide (singularScaleInt front:SBottom) a).map e=
    scaledSide (e (singularScaleInt front:SBottom)) (a.map e) at pm
  change _=ure id y ((scaledSide (singularScaleInt front:SBottom) a).map e)
  rw [pm]
  change ure id y (scaledSide (singularScaleInt front:STopR front)
    ((singularDegree30Low front).map (fun a=>horner (singularURootR front) (a.take 2))))=
    ure id y (scaledSide (e (singularScaleInt front:SBottom))
      (((singularDegree30Low front).map (fun a=>horner (root singularKappaInt) (a.take 2))).map e))
  simp only [map_intCast,List.map_map,Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro c _
  have hm := (ringProgram e).horner_map (root singularKappaInt) (c.take 2)
  change e (horner (root singularKappaInt) (c.take 2))=horner (e (root singularKappaInt)) (c.take 2) at hm
  rw [mz] at hm
  exact hm.symm

def singularZMap (front : Bool) :
    @ProgramMap SingularZVec (STopR front) (singularZOps front) (ringArith _) := by
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  letI : Arithmetic SingularZVec := singularZOps front
  exact vectorRead (singularUMap front) (singularYRootR front) singularUVZero (singularUMap_zero front)
    (singularYRel front) (singularYRel_top front)

abbrev singularZR (front : Bool) : SingularZVec→STopR front :=
  @ProgramMap.f _ _ (singularZOps front) (ringArith _) (singularZMap front)

theorem singularZMap_Y (front : Bool) : singularZR front (singularYVal front)=singularYRootR front := by
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  change ure (singularUR front) (singularYRootR front) [numR 0,numR 1]=_
  simp [ure,ProgramMap.num,native_num]

theorem singularZMap_U (front : Bool) :
    singularZR front (gConst (singularUVal (singularPrime front)))=singularURootR front := by
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  change ure (singularUR front) (singularYRootR front) [singularUVal (singularPrime front)]=_
  simp [ure,singularUMap_val]

theorem singularZIsOne_sound (front : Bool) (a : SingularZVec) (h : singularZIsOne front a=true) :
    singularZR front a=1 := by
  letI : Arithmetic Nat := residueOps (singularPrime front)
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  letI : Arithmetic SingularZVec := singularZOps front
  let uf := ure (fun n:Nat=>(n:STopR front)) (singularURootR front)
  let vf := ure uf (singularYRootR front)
  have q (r : SingularZVec) : vf ((fill r).map fill)=singularZR front r := by
    dsimp [vf]
    rw [ure_map_comp]
    have k (x : SingularUVec) : uf (fill x)=singularUR front x :=
      read_fill (fun n:Nat=>(n:STopR front))
        (map_zero_num (singularModMap front (singularBaseToTop front))) _ _
    simp only [k]
    change ure (singularUR front) (singularYRootR front) (fill r)=_
    exact read_fill _ (map_zero_num (singularUMap front)) _ _
  change ((fill a).map fill==(fill (numR 1:SingularZVec)).map fill)=true at h
  have ly := congrArg vf (beq_iff_eq.mp h)
  rw [q,q] at ly
  exact ly.trans (((singularZMap front).int 1).trans Int.cast_one)

#print axioms singularZIsOne_sound

end
end RKResearch.Certified.MixedResidue.AAFour
end
