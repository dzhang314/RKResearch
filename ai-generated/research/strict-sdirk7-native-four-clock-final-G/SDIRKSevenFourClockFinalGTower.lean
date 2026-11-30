module
public import SDIRKSevenFourClockFinalGProgram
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

def fourGVRead (v : K) (h : rearGhostCubic v=0) : ProgramMap GVVec K :=
  vectorRead (coeffIntMap K) v (·==0) (fun i hi=>by rw [beq_iff_eq.mp hi]; exact Int.cast_zero)
    fourGVRel (by
      change ure (fun i :Int=>(i:K)) v [-2,1,4]=v^3
      norm_num [ure]
      unfold rearGhostCubic at h
      linear_combination -h)

theorem fourGVRead_zero (v : K) (h : rearGhostCubic v=0) (x : GVVec)
    (e : fourGVZero x=true) : (fourGVRead v h).f x=0 :=
  coeffEval_of_zero (fun n:Int=>(n:K)) v x.val _ e (fun n hn=>by rw [beq_iff_eq.mp hn,Int.cast_zero])

theorem fourGVRead_root (v : K) (h : rearGhostCubic v=0) :
    (fourGVRead v h).f fourGVRoot=v := by
  change ure (fun n:Int=>(n:K)) v [0,1]=v
  simp [ure]

theorem fourGZRel_read (z v : K) (j : rearGhostCubic v=0) (d : fourClockD z v=0) :
    ure (fourGVRead v j).f ((-8:K)*z) fourGZRel.val=(((-8:K)*z)^6) := by
  have j3 : v^3=4*v^2+v-2 := by unfold rearGhostCubic at j; linear_combination j
  have r := d
  unfold fourClockD at r
  rw [j3] at r
  unfold fourClockD₃ fourClockD₂ fourClockD₁ fourClockD₀ scaledLegendre3 scaledLegendre4 at r
  change ure (fourGVRead v j).f ((-8:K)*z)
    [fourGVLoad [45875200,-183500800,-321126400],
     fourGVLoad [0,-51609600,-68812800],fourGVLoad [-1658880,-5468160,-4669440],
     fourGVLoad [-172800,-277120,-117760],fourGVLoad [-6720,-6720,-960],
     fourGVLoad [-120,-60,0]] = (((-8:K)*z)^6)
  simp only [ure_cons]
  change
    ure (fun i:Int=>(i:K)) v [45875200,-183500800,-321126400]+(-8*z)*(
      ure (fun i:Int=>(i:K)) v [0,-51609600,-68812800]+(-8*z)*(
      ure (fun i:Int=>(i:K)) v [-1658880,-5468160,-4669440]+(-8*z)*(
      ure (fun i:Int=>(i:K)) v [-172800,-277120,-117760]+(-8*z)*(
      ure (fun i:Int=>(i:K)) v [-6720,-6720,-960]+(-8*z)*(
      ure (fun i:Int=>(i:K)) v [-120,-60,0]+(-8*z)*ure (fourGVRead v j).f (-8*z) [])))))=(-8*z)^6
  norm_num [ure]
  linear_combination (32768:K)*r

def fourGZRead (z v : K) (j : rearGhostCubic v=0) (d : fourClockD z v=0) :
    ProgramMap GZVec K :=
  vectorRead (fourGVRead v j) ((-8:K)*z) fourGVZero (fourGVRead_zero v j)
    fourGZRel (fourGZRel_read z v j d)

theorem fourGZRead_zero (z v : K) (j : rearGhostCubic v=0) (d : fourClockD z v=0)
    (x : GZVec) (e : fourGZZero x=true) : (fourGZRead z v j d).f x=0 :=
  coeffEval_of_zero (fourGVRead v j).f ((-8:K)*z) x.val _ e (fourGVRead_zero v j)

theorem fourGZRead_scaling_root (z v : K) (j : rearGhostCubic v=0) (d : fourClockD z v=0) :
    (fourGZRead z v j d).f fourGZRoot=(-8:K)*z := by
  change ure (fourGVRead v j).f ((-8:K)*z) [numR 0,numR 1]=_
  simp [ure,ProgramMap.num,native_num]

theorem fourGZRead_reg_v (z v : K) (j : rearGhostCubic v=0) (d : fourClockD z v=0) :
    (fourGZRead z v j d).f (gConst fourGVRoot)=v := by
  change ure (fourGVRead v j).f ((-8:K)*z) [fourGVRoot]=_
  simp [ure,fourGVRead_root]


end
end RKResearch.Certified.MixedResidue.AAFour
end
