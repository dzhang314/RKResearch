module
public import SDIRKSevenFourClockRearZ9Program
public import SDIRKSevenFourClockRearZProjection
public import SDIRKSevenFourClockFinalGTower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector

noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic RZZ := rearZ9Ops

theorem rearZ9_rel_at (z : K) (h : fourRearZF9 z=0) :
    ure (fun i:Int=>(i:K)) (83*z) rearZ9Rel.val=(83*z)^9 := by
  let ρ := coeffIntMap K
  have lp : rearZ9Low.length=9 := by rfl
  have e : (scaledSide (83:Int) rearZ9Low).map (fun n:Int=>(n:K))=
      scaledSide (83:K) (rearZ9Low.map (fun n:Int=>(n:K))) := by
    have w := scaledSide_map ρ (83:Int) rearZ9Low
    change (scaledSide (83:Int) rearZ9Low).map (fun n:Int=>(n:K))=
      scaledSide ((83:Int):K) (rearZ9Low.map (fun n:Int=>(n:K))) at w
    simpa using w
  have p : ure id z (rearZ9Low.map (fun n:Int=>(n:K)))=horner z rearZ9Low := by
    rw [ure_map_comp]
    exact ure_horner _ _
  have q : (83:K)*z^9+horner z rearZ9Low=fourRearZF9 z := by
    norm_num [rearZ9Low,horner,fourRearZF9]
    ring
  change ure (fun n:Int=>(n:K)) (83*z) (scaledSide 83 rearZ9Low)=(83*z)^9
  rw [show ure (fun n:Int=>(n:K)) (83*z) (scaledSide 83 rearZ9Low)=
      ure id (83*z) ((scaledSide 83 rearZ9Low).map (fun n:Int=>(n:K))) from
      (ure_map_comp (fun n:Int=>(n:K)) id _ _).symm,
    e,ure_native_scaled,List.length_map,lp,p]
  rw [h] at q
  linear_combination -(83:K)^8*q

def rearZ9Read (z : K) (h : fourRearZF9 z=0) : ProgramMap RZZ K :=
  vectorRead (coeffIntMap K) (83*z) (·==0) (fun i hi=>by rw [beq_iff_eq.mp hi]; exact Int.cast_zero)
    rearZ9Rel (rearZ9_rel_at z h)

theorem rearZ9Read_root (z : K) (h : fourRearZF9 z=0) :
    (rearZ9Read z h).f rearZ9Root=83*z := by
  change ure (fun n:Int=>(n:K)) (83*z) [0,1]=_
  simp [ure]

theorem rearZ9Read_zero (z : K) (h : fourRearZF9 z=0) (t : RZZ) (v : rearZ9Zero t=true) :
    (rearZ9Read z h).f t=0 :=
  coeffEval_of_zero (fun n:Int=>(n:K)) (83*z) t.val _ v (fun n hn=>by rw [beq_iff_eq.mp hn,Int.cast_zero])

#print axioms rearZ9_rel_at
end
end RKResearch.Certified.MixedResidue.AAFour
end
