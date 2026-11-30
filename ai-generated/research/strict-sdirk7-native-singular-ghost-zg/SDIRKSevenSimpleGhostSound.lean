module
public import SDIRKSevenSimpleGhostData
public import SDIRKSevenVisibleGhostExactSound
public import SDIRKSevenTerminalGhostCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith
local instance (A:Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

def simpleRearCoeffs (rear : Bool) (v : K) : Fin 3→K :=
  if rear then ghostCausalCoeffs v else zeroCausalCoeffs

def simpleRearRelation (rear : Bool) (v : K) : Prop :=
  if rear then rearGhostCubic v=0 else v=0

def simpleWRead (rear : Bool) (u v : K) (hu : arithmeticKappa u=0)
    (hv : simpleRearRelation rear v) :
    @ProgramMap SimpleW K (simpleWArith rear) (ringArith K) :=
  vectorRead (ghostVRead u hu) v ghostVZero (ghostVRead_zero u hu) (simpleWRel rear) (by
    cases rear
    · change v=0 at hv
      change ure (ghostVRead u hu).f v []=v^3
      simp [hv,ure]
    · change rearGhostCubic v=0 at hv
      change ure (ghostVRead u hu).f v [((-2:Int):GhostV),numR 1,numR 4]=v^3
      simp only [ure_cons,ProgramMap.int,ProgramMap.num,native_num]
      norm_num [ure]
      unfold rearGhostCubic at hv
      linear_combination -hv)

def simpleWReadAt (rear : Bool) (u v : K) (hu : arithmeticKappa u=0)
    (hv : simpleRearRelation rear v) : SimpleW→K :=
  @ProgramMap.f SimpleW K (simpleWArith rear) (ringArith K) (simpleWRead rear u v hu hv)

theorem simpleWRead_zero (rear : Bool) (u v : K) (hu : arithmeticKappa u=0)
    (hv : simpleRearRelation rear v) (x : SimpleW) (h : ghostUZero x=true) :
    simpleWReadAt rear u v hu hv x=0 := by
  change coeffEval (ghostVRead u hu).f v x.val=0
  exact coeffEval_of_zero _ _ _ _ h (ghostVRead_zero u hu)

theorem simpleWRead_root (rear : Bool) (u v : K) (hu : arithmeticKappa u=0)
    (hv : simpleRearRelation rear v) : simpleWReadAt rear u v hu hv simpleWRoot=v := by
  change ure (ghostVRead u hu).f v [numR 0,numR 1]=v
  simp [ure,ProgramMap.num,native_num]

theorem simpleWRead_u (rear : Bool) (u v : K) (hu : arithmeticKappa u=0)
    (hv : simpleRearRelation rear v) : simpleWReadAt rear u v hu hv (gConst ghostVRoot)=u := by
  change ure (ghostVRead u hu).f v [ghostVRoot]=u
  simp [ure,ghostVRead_root]

section Tape
variable {A : Type*} [Arithmetic A] (f : ProgramMap A K)

theorem simpleZeroBank_read (i : Fin 3) : f.f (simpleZBank i)=2*zeroCausalCoeffs i := by
  fin_cases i <;> norm_num [simpleZBank,zeroCausalCoeffs,ProgramMap.num,ProgramMap.neg,native_num]

theorem simpleFrontBank_read (front : Bool) (u : A) (i : Fin 3) :
    f.f ((if front then ghostBank false u else simpleZBank) i)=2*causalPhaseCoeffs (f.f u) front i := by
  cases front
  · rw [Z_causal_coeffs]
    exact simpleZeroBank_read f i
  · rw [A_causal_coeffs]
    exact ghostBank_read f false u i

theorem simpleRearBank_read (rear : Bool) (v : A) (i : Fin 3) :
    f.f ((if rear then simpleGBank v else simpleZBank) i)=2*simpleRearCoeffs rear (f.f v) i := by
  cases rear
  · exact simpleZeroBank_read f i
  · fin_cases i <;> norm_num [simpleGBank,simpleRearCoeffs,ghostCausalCoeffs,causalCoeffs,
      ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.num,native_num]; ring

theorem simpleGhostDifference_no_common {front rear : Bool} {z u v c d : A} {n : Int}
    (h : f.f (simpleGhostPairDifference front rear z u v c d n)=0) (hn : n≠0)
    (q : causalQ (f.f z) (causalPhaseCoeffs (f.f u) front) (simpleRearCoeffs rear (f.f v))=0)
    (p : causalP (f.f z) (causalPhaseCoeffs (f.f u) front) (simpleRearCoeffs rear (f.f v))=0) : False := by
  let H : Fin 3→A := if front then ghostBank false u else simpleZBank
  let B : Fin 3→A := if rear then simpleGBank v else simpleZBank
  have hf : ∀ i, f.f (H i)=2*causalPhaseCoeffs (f.f u) front i := simpleFrontBank_read f front u
  have hb : ∀ i, f.f (B i)=2*simpleRearCoeffs rear (f.f v) i := simpleRearBank_read f rear v
  have zq : f.f (ghostPairTapeQ z H B)=0 := by
    rw [ghostPairTapeQ_read f z H B 2 2 _ _ hf hb,q,mul_zero]
  have zp : f.f (ghostPairTapeP z H B)=0 := by
    rw [ghostPairTapeP_read f z H B 2 2 _ _ hf hb,p,mul_zero]
  change f.f (c*ghostPairTapeQ z H B+d*ghostPairTapeP z H B ⊖ (n:A))=0 at h
  simp only [ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.int,zq,zp,
    mul_zero,zero_add,subR,neg_eq_zero] at h
  exact (Int.cast_ne_zero.mpr hn) h
end Tape

theorem no_simple_ghost_contact {front rear : Bool} {z u v : K} {t : VisibleGhostExact}
    (receipt : simpleGhostPassed front rear t=true) (hn : t.norm≠0)
    (hu : arithmeticKappa u=0) (hv : simpleRearRelation rear v)
    (q : causalQ z (causalPhaseCoeffs u front) (simpleRearCoeffs rear v)=0)
    (p : causalP z (causalPhaseCoeffs u front) (simpleRearCoeffs rear v)=0) : False := by
  letI : Arithmetic SimpleW := simpleWArith rear
  let f := simpleWRead rear u v hu hv
  let g := coeffListMap f z
  let a : List SimpleW := [numR 0,numR 1]
  let x : List SimpleW := [gConst ghostVRoot]
  let y : List SimpleW := [simpleWRoot]
  have e : g.f (simpleGhostDifference front rear t)=0 :=
    coeffEval_of_zero f.f z _ _ receipt (simpleWRead_zero rear u v hu hv)
  change g.f (simpleGhostPairDifference front rear a x y
      (t.qWeight.map ghostULoad) (t.pWeight.map ghostULoad) t.norm)=0 at e
  have zz : g.f a=z := ghostListRead_root f z
  have zzU : g.f x=u := (ghostListRead_const f z _).trans (simpleWRead_u rear u v hu hv)
  have zzV : g.f y=v := (ghostListRead_const f z _).trans (simpleWRead_root rear u v hu hv)
  refine simpleGhostDifference_no_common g e hn ?_ ?_
  · simpa only [zz,zzU,zzV] using q
  · simpa only [zz,zzU,zzV] using p

structure SimpleGhostReplays : Prop where
  az : simpleGhostPassed true false simpleGhostExactAZ=true
  zg : simpleGhostPassed false true simpleGhostExactZG=true
  ag : simpleGhostPassed true true simpleGhostExactAG=true

end
end RKResearch.Certified.MixedResidue.AAFour
end
