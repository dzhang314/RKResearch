module
public import SDIRKSevenFourClockRearA16Program
public import SDIRKSevenFourClockRearAProjection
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
local instance : Arithmetic RAZ := rearA16Ops

theorem rearA16_rel_at (z : K) (h : fourRearAF16 z=0) :
    ure (fun i:Int=>(i:K)) (157*z) rearA16Rel.val=(157*z)^16 := by
  let ρ := coeffIntMap K
  have lp : rearA16Low.length=16 := by rfl
  have e : (scaledSide (157:Int) rearA16Low).map (fun n:Int=>(n:K))=
      scaledSide (157:K) (rearA16Low.map (fun n:Int=>(n:K))) := by
    have w := scaledSide_map ρ (157:Int) rearA16Low
    change (scaledSide (157:Int) rearA16Low).map (fun n:Int=>(n:K))=
      scaledSide ((157:Int):K) (rearA16Low.map (fun n:Int=>(n:K))) at w
    simpa using w
  have p : ure id z (rearA16Low.map (fun n:Int=>(n:K)))=horner z rearA16Low := by
    rw [ure_map_comp]
    exact ure_horner _ _
  have q : (157:K)*z^16+horner z rearA16Low=fourRearAF16 z := by
    norm_num [rearA16Low,horner,fourRearAF16]
    ring
  change ure (fun n:Int=>(n:K)) (157*z) (scaledSide 157 rearA16Low)=(157*z)^16
  rw [show ure (fun n:Int=>(n:K)) (157*z) (scaledSide 157 rearA16Low)=
      ure id (157*z) ((scaledSide 157 rearA16Low).map (fun n:Int=>(n:K))) from
      (ure_map_comp (fun n:Int=>(n:K)) id _ _).symm,
    e,ure_native_scaled,List.length_map,lp,p]
  rw [h] at q
  linear_combination -(157:K)^15*q

def rearA16Read (z : K) (h : fourRearAF16 z=0) : ProgramMap RAZ K :=
  vectorRead (coeffIntMap K) (157*z) (·==0) (fun i hi=>by rw [beq_iff_eq.mp hi]; exact Int.cast_zero)
    rearA16Rel (rearA16_rel_at z h)

theorem rearA16Read_root (z : K) (h : fourRearAF16 z=0) :
    (rearA16Read z h).f rearA16Root=157*z := by
  change ure (fun n:Int=>(n:K)) (157*z) [0,1]=_
  simp [ure]

theorem rearA16Read_zero (z : K) (h : fourRearAF16 z=0) (t : RAZ) (v : rearA16Zero t=true) :
    (rearA16Read z h).f t=0 :=
  coeffEval_of_zero (fun n:Int=>(n:K)) (157*z) t.val _ v (fun n hn=>by rw [beq_iff_eq.mp hn,Int.cast_zero])

theorem rearA16Raw_lead_read {A : Type*} [Arithmetic A] (f : ProgramMap A K)
    (y : A) (z : K) (yr : f.f y=157*z) :
    f.f (rearA16N y)= -((157:K)^9*(fourRearARead0 z/80)) ∧
    f.f (rearA16D y)= (157:K)^9*(fourRearARead1 z/80) := by
  constructor <;> simp only [rearA16N,rearA16D,ProgramMap.horner_map,yr,
    fourRearARead0,fourRearARead1,fourClockD₀,fourClockD₁,fourClockD₂,fourClockD₃,
    scaledLegendre3,scaledLegendre4]
  all_goals norm_num [horner]
  all_goals ring

theorem rearA16_actual_gap_read (z v : K) (q : fourRearAF16 z=0)
    (r : fourRearARead0 z+v*fourRearARead1 z=0) :
    (rearA16Read z q).f (rearA16N rearA16Root)=(rearA16Read z q).f rearA16RawGap*v := by
  obtain ⟨hn,hd⟩ := rearA16Raw_lead_read (rearA16Read z q) rearA16Root z (rearA16Read_root z q)
  unfold rearA16RawGap
  rw [hn,hd]
  linear_combination -(157:K)^9/80*r

theorem rearA16_unit_nonzero (z : K) (h : fourRearAF16 z=0) {t w : RAZ} {n : Int}
    (nz : n≠0) (passed : rearA16Pass t w n=true) : (rearA16Read z h).f t≠0 := by
  intro e
  let f := rearA16Read z h
  have d := rearA16Read_zero z h _ passed
  change f.f (w*t ⊖ (n:RAZ))=0 at d
  change f.f t=0 at e
  simp only [subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.int,e,mul_zero,zero_add,neg_eq_zero] at d
  exact (Int.cast_ne_zero.mpr nz) d

theorem rearA16_actual_affine_leader {z : K} (q : fourRearAF16 z=0)
    {w : RAZ} {n : Int} (nz : n≠0) (p : rearA16Pass rearA16RawGap w n=true) :
    fourRearARead1 z≠0 := by
  intro r
  have e := rearA16_unit_nonzero z q nz p
  have d := (rearA16Raw_lead_read (rearA16Read z q) rearA16Root z (rearA16Read_root z q)).2
  change (rearA16Read z q).f rearA16RawGap = _ at d
  apply e
  rw [d,r,zero_div,mul_zero]

#print axioms rearA16_actual_gap_read
#print axioms rearA16_actual_affine_leader
end
end RKResearch.Certified.MixedResidue.AAFour
end
