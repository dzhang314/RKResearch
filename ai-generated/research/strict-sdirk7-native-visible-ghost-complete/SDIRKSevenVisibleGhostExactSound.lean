module
public import SDIRKSevenVisibleGhostTapeSound
public import SDIRKSevenVisibleGhostExactData
public import SDIRKSevenAACoeffEval
public import SDIRKSevenTowerVectorSound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith
local instance : Arithmetic GhostU := ghostUArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

def ghostVRead (v : K) (h : arithmeticKappa v=0) : ProgramMap GhostV K :=
  vectorRead (coeffIntMap K) v (·==0) (fun i hi=>by rw [beq_iff_eq.mp hi]; exact Int.cast_zero)
    ghostVRel (by
      change ure (fun i :Int=>(i:K)) v [1,2]=v^2
      norm_num [ure]
      unfold arithmeticKappa at h
      linear_combination h)

theorem ghostVRead_zero (v : K) (h : arithmeticKappa v=0) (x : GhostV)
    (e : ghostVZero x=true) : (ghostVRead v h).f x=0 := by
  change coeffEval (fun n : Int=>(n:K)) v x.val=0
  exact coeffEval_of_zero _ _ _ _ e (fun n hn=>by rw [beq_iff_eq.mp hn,Int.cast_zero])

theorem ghostVRead_root (v : K) (h : arithmeticKappa v=0) : (ghostVRead v h).f ghostVRoot=v := by
  change ure (fun n : Int=>(n:K)) v [0,1]=v
  simp [ure]

def ghostURead (a v : K) (hv : arithmeticKappa v=0) (ha : a^3-12*a^2+12*a+32=0) :
    ProgramMap GhostU K :=
  vectorRead (ghostVRead v hv) a ghostVZero (ghostVRead_zero v hv) ghostURel (by
    change ure (ghostVRead v hv).f a [((-32:Int):GhostV),((-12:Int):GhostV),((12:Int):GhostV)]
      =a^3
    simp only [ure_cons,ProgramMap.int]
    norm_num [ure]
    linear_combination -ha)

theorem ghostURead_zero (a v : K) (hv : arithmeticKappa v=0) (ha : a^3-12*a^2+12*a+32=0)
    (x : GhostU) (e : ghostUZero x=true) : (ghostURead a v hv ha).f x=0 := by
  change coeffEval (ghostVRead v hv).f a x.val=0
  exact coeffEval_of_zero _ _ _ _ e (ghostVRead_zero v hv)

theorem ghostURead_root (a v : K) (hv : arithmeticKappa v=0) (ha : a^3-12*a^2+12*a+32=0) :
    (ghostURead a v hv ha).f ghostURoot=a := by
  change ure (ghostVRead v hv).f a [numR 0,numR 1]=a
  simp [ure,ProgramMap.num,native_num]

theorem ghostURead_V (a v : K) (hv : arithmeticKappa v=0) (ha : a^3-12*a^2+12*a+32=0) :
    (ghostURead a v hv ha).f (gConst ghostVRoot)=v := by
  change ure (ghostVRead v hv).f a [ghostVRoot]=v
  simp [ure,ghostVRead_root]

section Generic
variable {A : Type*} [Arithmetic A] (f : ProgramMap A K) (x : K)

omit [CharZero K] in
theorem ghostListRead_root : (coeffListMap f x).f [numR 0,numR 1]=x := by
  change coeffEval f.f x [numR 0,numR 1]=x
  simp [coeffEval,ProgramMap.num,native_num]

omit [CharZero K] in
theorem ghostListRead_const (a : A) : (coeffListMap f x).f [a]=f.f a := by
  change coeffEval f.f x [a]=f.f a
  simp [coeffEval]

omit [CharZero K] in
theorem ghostHorizon_read (k : Nat) (u : A) : f.f (ghostHorizon k u)=2+(k:K)*f.f u := by
  simp [ghostHorizon,ProgramMap.mul,ProgramMap.add,ProgramMap.num,native_num]

theorem ghostCombination_no_common {scaled : Bool} {z u v c d : A} {n : Int}
    (h : f.f (ghostCombination scaled z u v c d n)=0) (hn : n≠0)
    (hq : causalQ (f.f z) (arithmeticCoeffs (ghostBankGap scaled (f.f u))) (arithmeticCoeffs (f.f v))=0)
    (hp : causalP (f.f z) (arithmeticCoeffs (ghostBankGap scaled (f.f u))) (arithmeticCoeffs (f.f v))=0) : False := by
  simp only [ghostCombination,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.int,
    ghostTapeQ_read,ghostTapeP_read,hq,hp,mul_zero,zero_add,subR,neg_eq_zero] at h
  exact (Int.cast_ne_zero.mpr hn) h

end Generic

/-- The exact Bézout witness for z=2+ku is interpreted directly in any
characteristic-zero field. There is no modular candidate reduction. -/
theorem no_visible_ghost_live_contact {k : Nat} {v u : K} {t : VisibleGhostExact}
    (paid : ghostLivePassed k t=true) (hn : t.norm≠0) (hv : arithmeticKappa v=0)
    (hq : causalQ (2+(k:K)*u) (arithmeticCoeffs u) (arithmeticCoeffs v)=0)
    (hp : causalP (2+(k:K)*u) (arithmeticCoeffs u) (arithmeticCoeffs v)=0) : False := by
  let f := ghostVRead v hv
  let g := coeffListMap f u
  let a : List GhostV := [numR 0,numR 1]
  let b : List GhostV := [ghostVRoot]
  let c := t.qWeight.map (fun row=>ghostVLoad (row.headD []))
  let d := t.pWeight.map (fun row=>ghostVLoad (row.headD []))
  let w := ghostHorizon k a
  have e : g.f (ghostLiveDifference k t)=0 :=
    coeffEval_of_zero f.f u _ _ paid (ghostVRead_zero v hv)
  change g.f (ghostCombination false w a b c d t.norm)=0 at e
  have ru : g.f a=u := ghostListRead_root f u
  have rv : g.f b=v := (ghostListRead_const f u ghostVRoot).trans (ghostVRead_root v hv)
  have rz : g.f w=2+(k:K)*u := by rw [show g.f w=2+(k:K)*g.f a from ghostHorizon_read g k a,ru]
  refine ghostCombination_no_common g e hn ?_ ?_
  · simpa only [rz,ru,rv,ghostBankGap,Bool.false_eq_true,↓reduceIte] using hq
  · simpa only [rz,ru,rv,ghostBankGap,Bool.false_eq_true,↓reduceIte] using hp

/-- The pure-third case uses the integral cubic a=4u to construct
an exact, doubly monic characteristic-zero quotient, not a field test. -/
theorem no_visible_ghost_pure_contact {v u z : K} {t : VisibleGhostExact}
    (paid : ghostPurePassed t=true) (hn : t.norm≠0)
    (hv : arithmeticKappa v=0) (hu : pureThirdPolynomial u=0)
    (hq : causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)=0)
    (hp : causalP z (arithmeticCoeffs u) (arithmeticCoeffs v)=0) : False := by
  let a := 4*u
  have ha : a^3-12*a^2+12*a+32=0 := by
    unfold pureThirdPolynomial at hu
    dsimp [a]
    linear_combination (16:K)*hu
  let f := ghostURead a v hv ha
  let g := coeffListMap f z
  let a0 : List GhostU := [ghostURoot]
  let b0 : List GhostU := [gConst ghostVRoot]
  let q0 : List GhostU := [numR 0,numR 1]
  have e : g.f (ghostPureDifference t)=0 :=
    coeffEval_of_zero f.f z _ _ paid (ghostURead_zero a v hv ha)
  change g.f (ghostCombination true q0 a0 b0 (t.qWeight.map ghostULoad) (t.pWeight.map ghostULoad) t.norm)=0 at e
  have rz : g.f q0=z := ghostListRead_root f z
  have rv : g.f b0=v := (ghostListRead_const f z _).trans (ghostURead_V a v hv ha)
  have ra : g.f a0=a := (ghostListRead_const f z _).trans (ghostURead_root a v hv ha)
  have gap : ghostBankGap true a=u := by
    change (4*u)/4=u
    ring
  refine ghostCombination_no_common g e hn ?_ ?_
  · simpa only [rz,ra,rv,gap] using hq
  · simpa only [rz,ra,rv,gap] using hp

structure VisibleGhostExactReplays : Prop where
  live0 : ghostLivePassed 0 ghostExact0=true
  live1 : ghostLivePassed 1 ghostExact1=true
  live2 : ghostLivePassed 2 ghostExact2=true
  pure3 : ghostPurePassed ghostExact3=true

theorem no_visible_ghost_AA_contact_of_replays (e : VisibleGhostExactReplays)
    {z u v : K} (p : VisibleGhostAAContact z u v) : False := by
  rcases p.head with h|h|h|h
  · refine no_visible_ghost_live_contact (u:=u) e.live0 (by decide) p.rearKappa ?_ ?_
    · simpa [h] using p.q
    · simpa [h] using p.p
  · refine no_visible_ghost_live_contact (u:=u) e.live1 (by decide) p.rearKappa ?_ ?_
    · simpa [h] using p.q
    · simpa [h] using p.p
  · refine no_visible_ghost_live_contact (u:=u) e.live2 (by decide) p.rearKappa ?_ ?_
    · simpa [h] using p.q
    · simpa [h] using p.p
  · exact no_visible_ghost_pure_contact e.pure3 (by decide) p.rearKappa h p.q p.p

#print axioms no_visible_ghost_AA_contact_of_replays
end
end RKResearch.Certified.MixedResidue.AAFour
end
