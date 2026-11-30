module
public import SDIRKSevenSingularRankSixty
public import SDIRKSevenResidueSound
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

def singularBaseToTop (front : Bool) : SBase front→+*STopR front :=
  (STopBaseUp front).comp (algebraMap (SBase front) (SBottomR front))

abbrev singularURootR (front : Bool) : STopR front :=
  STopBaseUp front (root (singularKappaInt.map (SRed0 front)))

abbrev singularYRootR (front : Bool) : STopR front := root (SPbar front)

theorem singular_nat_cast_mod {R : Type*} [CommRing R] (front : Bool)
    (φ : SBase front→+*R) (n : Nat) : ((n%singularPrime front:Nat):R)=(n:R) := by
  simpa only [map_natCast] using congrArg φ (ZMod.natCast_mod n (singularPrime front))

def singularModMap {R : Type*} [CommRing R] (front : Bool) (φ : SBase front→+*R) :
    @ProgramMap Nat R (residueOps (singularPrime front)) (ringArith R) := by
  letI : Arithmetic Nat := residueOps (singularPrime front)
  refine ⟨fun n=>(n:R),?_,?_,?_,?_,?_⟩
  · exact cast_fromInt φ (by have := singular_prime_gt_one front; omega)
  · intro a b
    exact (singular_nat_cast_mod front φ (a+b)).trans (Nat.cast_add a b)
  · intro a b
    exact (singular_nat_cast_mod front φ (a*b)).trans (Nat.cast_mul a b)
  · intro a
    exact (cast_fromInt φ (by have := singular_prime_gt_one front; omega) (-(Int.ofNat a))).trans (by simp)
  · intro _
    exact Nat.cast_zero

theorem singularURel_top (front : Bool) :
    ure (fun n:Nat=>(n:STopR front)) (singularURootR front) singularURel.val=
      (singularURootR front)^2 := by
  let p := singularKappaInt.map (SRed0 front)
  let u := root p
  have e : singularKappaInt.eval₂ ((algebraMap (SBase front) (SBottomR front)).comp (SRed0 front)) u=0 := by
    rw [←eval₂_map,MonicQuotient.eval₂_root,MonicQuotient.mk_self]
  change ((X^2-polyList [1,2]:ℤ[X])).eval₂
    ((algebraMap (SBase front) (SBottomR front)).comp (SRed0 front)) u=0 at e
  rw [eval₂_sub,eval₂_X_pow,polyList_eval] at e
  simp only [ure_cons,RingHom.comp_apply,SRed0,map_intCast] at e
  have h : u^2=1+u*2 := by
    simp [ure] at e
    exact sub_eq_zero.mp e
  have j := congrArg (STopBaseUp front) h
  simp only [map_pow,map_add,map_one,map_mul,map_ofNat] at j
  change ure (fun n:Nat=>(n:STopR front)) (singularURootR front) [1,2]=_
  simpa [ure] using j.symm

def singularUMap (front : Bool) :
    @ProgramMap SingularUVec (STopR front) (singularUOps (singularPrime front)) (ringArith _) := by
  letI : Arithmetic Nat := residueOps (singularPrime front)
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  refine vectorRead (singularModMap front (singularBaseToTop front)) (singularURootR front) (·==0) ?_
    singularURel (singularURel_top front)
  intro n h
  change (n:STopR front)=0
  rw [beq_iff_eq.mp h,Nat.cast_zero]

abbrev singularUR (front : Bool) : SingularUVec→STopR front :=
  @ProgramMap.f _ _ (singularUOps (singularPrime front)) (ringArith _) (singularUMap front)

theorem singularUMap_val (front : Bool) :
    singularUR front (singularUVal (singularPrime front))=singularURootR front := by
  letI : Arithmetic Nat := residueOps (singularPrime front)
  change ure (singularModMap front (singularBaseToTop front)).f (singularURootR front) [numR 0,numR 1]=_
  simp [ure,ProgramMap.num,native_num]

theorem singularUMap_zero (front : Bool) (u : SingularUVec) (h : singularUVZero u=true) :
    singularUR front u=0 := by
  change ure (fun n:Nat=>(n:STopR front)) (singularURootR front) u.val=0
  exact coeffEval_of_zero _ _ _ _ h (fun c z=>by rw [beq_iff_eq.mp z,Nat.cast_zero])


end
end RKResearch.Certified.MixedResidue.AAFour
end
