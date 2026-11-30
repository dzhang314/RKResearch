module
public import SDIRKSevenFourClockGZData
public import SDIRKSevenFourClockRearCuts
public import SDIRKSevenSimpleGhostSound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector
open scoped Matrix

noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic K := ringArith K
local instance : Arithmetic GhostCubic := ghostCubicArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

theorem fourClockDTape_read {A : Type*} [Arithmetic A] (f : ProgramMap A K) (z v : A) :
    f.f (fourClockDTape z v)=fourClockD (f.f z) (f.f v) := by
  simp only [fourClockDTape,fourTapeLeg3,fourTapeLeg4,subR,ProgramMap.add,ProgramMap.neg,
    ProgramMap.mul,ProgramMap.power,ProgramMap.num,native_num,native_pow,fourClockD,
    fourClockD₃,fourClockD₂,fourClockD₁,fourClockD₀,scaledLegendre3,scaledLegendre4]
  ring

def ghostCubicRead (v : K) (h : rearGhostCubic v=0) : ProgramMap GhostCubic K :=
  vectorRead (coeffIntMap K) v (·==0) (fun a e=>by rw [beq_iff_eq.mp e]; exact Int.cast_zero)
    ghostCubicRelation (by
      change ure (fun n : Int=>(n:K)) v [-2,1,4]=v^3
      norm_num [ure]
      unfold rearGhostCubic at h
      linear_combination -h)

theorem ghostCubicRead_zero (v : K) (h : rearGhostCubic v=0) (a : GhostCubic)
    (e : ghostCubicZero a=true) : (ghostCubicRead v h).f a=0 := by
  change coeffEval (fun n : Int=>(n:K)) v a.val=0
  exact coeffEval_of_zero _ _ _ _ e (fun n h=>by rw [beq_iff_eq.mp h,Int.cast_zero])

theorem ghostCubicRead_root (v : K) (h : rearGhostCubic v=0) :
    (ghostCubicRead v h).f ghostCubicRoot=v := by
  change ure (fun n : Int=>(n:K)) v [0,1]=v
  simp [ure]

private theorem fourClockGZDiff_false {A : Type*} [Arithmetic A] (f : ProgramMap A K)
    {z v a b : A} {n : Int} (hn : n≠0)
    (d : fourClockD (f.f z) (f.f v)=0)
    (q : causalQ (f.f z) zeroCausalCoeffs (ghostCausalCoeffs (f.f v))=0)
    (e : f.f (fourClockGZDiff z v a b n)=0) : False := by
  let G := simpleGBank v
  have gg (i : Fin 3) : f.f (G i)=2*ghostCausalCoeffs (f.f v) i :=
    simpleRearBank_read f true v i
  have qq : f.f (ghostPairTapeQ z simpleZBank G)=0 := by
    rw [ghostPairTapeQ_read f z simpleZBank G 2 2 _ _ (simpleZeroBank_read f) gg,q,mul_zero]
  change f.f (a*fourClockDTape z v+b*ghostPairTapeQ z simpleZBank G ⊖ (n:A))=0 at e
  simp only [subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.int,
    fourClockDTape_read,d,qq,mul_zero,zero_add,neg_eq_zero] at e
  exact (Int.cast_ne_zero.mpr hn) e

/-- The entire degree-six D/Q pair is ruled out over characteristic zero
using the exact cubic-normal-form identity, not reduction of actual roots. -/
theorem no_four_clock_GZ_contacts (r : fourClockGZPass fourClockGZExact=true)
    {z v : K} (j : rearGhostCubic v=0) (d : fourClockD z v=0)
    (q : causalQ z zeroCausalCoeffs (ghostCausalCoeffs v)=0) : False := by
  let f := ghostCubicRead v j
  let g := coeffListMap f z
  let x : List GhostCubic := [numR 0,numR 1]
  let y : List GhostCubic := [ghostCubicRoot]
  have xz : g.f x=z := ghostListRead_root f z
  have yv : g.f y=v := (ghostListRead_const f z _).trans (ghostCubicRead_root v j)
  have read : g.f (fourClockGZDifference fourClockGZExact)=0 :=
    coeffEval_of_zero f.f z _ _ r (ghostCubicRead_zero v j)
  refine fourClockGZDiff_false g (z:=x) (v:=y) (by decide) ?_ ?_ read
  · simpa only [xz,yv] using d
  · simpa only [xz,yv] using q

end
end RKResearch.Certified.MixedResidue.AAFour

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_four_live_GZ_of_replay
    (r : fourClockGZPass fourClockGZExact=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (b5 : b 5=0) (frontZ : A 2 1=0) : False := by
  have d := (actual_four_clock_rear_cuts ho ha hd hγ cap cover).1
  have j := (actual_terminal_ghost_phase ho ha hd hγ b5).cubic
  have p := actual_terminal_ghost_contacts ho ha hd hγ b5 false frontZ
  have q : causalQ γ⁻¹ zeroCausalCoeffs (ghostCausalCoeffs (rearFirstGap γ A))=0 := by
    simpa only [Z_causal_coeffs,zeroCausalCoeffs] using p.nn
  exact no_four_clock_GZ_contacts r j d q

#print axioms no_actual_four_live_GZ_of_replay
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
