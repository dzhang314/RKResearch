module
public import SDIRKSevenAAOneExceptionalResidueProgram
public import SDIRKSevenAAOneExceptionalProjection
public import SDIRKSevenNormalizedVectorSound
public import SDIRKSevenAAJointProjection
public import SDIRKSevenThirdResidueSound
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant
open TowerVector Polynomial

noncomputable section
set_option linter.style.haveILetI false

abbrev ExcMod11 := ZMod 11
local instance : Arithmetic Nat := mod11ExceptionScalar
local instance : Arithmetic ExcMod11 := ringArith ExcMod11

theorem exc_mod11_cast (n : Nat) : ((n%11:Nat):ExcMod11)=(n:ExcMod11) := ZMod.natCast_mod n 11

def excMod11Read : @ProgramMap Nat ExcMod11 mod11ExceptionScalar (ringArith ExcMod11) where
  f := fun n=>(n:ExcMod11)
  int := cast_fromInt (RingHom.id ExcMod11) (by decide : 0<11)
  add := fun a b=>(exc_mod11_cast (a+b)).trans (Nat.cast_add a b)
  mul := fun a b=>(exc_mod11_cast (a*b)).trans (Nat.cast_mul a b)
  neg := fun a=>(cast_fromInt (RingHom.id ExcMod11) (by decide : 0<11) (-(Int.ofNat a))).trans (by simp)
  inv := fun _=>Nat.cast_zero

abbrev ExcVPoly (two : Bool) :=
  normalPolynomial excMod11Read (exceptionFNat two) (exceptionFInvN two)
abbrev ExcVR (two : Bool) := MonicQuotient.Q (ExcVPoly two)
abbrev excVRoot (two : Bool) := MonicQuotient.root (ExcVPoly two)

local instance (two : Bool) : Arithmetic (ExcVV two) := exceptionVArith two
local instance (two : Bool) : Arithmetic (ExcVR two) := ringArith (ExcVR two)

def exceptionVRRead (two : Bool) : ProgramMap (ExcVV two) (ExcVR two) :=
  normalizedRead excMod11Read (exceptionFNat two) (exceptionFInvN two) (·==0)
    (fun n h=>by change (n:ExcMod11)=0; rw [beq_iff_eq.mp h,Nat.cast_zero])
    (by cases two <;> decide)

theorem exceptionVRRead_shape (two : Bool) (p : ExcVV two) :
    (exceptionVRRead two).f p=ure (fun n:Nat=>(n:ExcVR two)) (excVRoot two) p.val := by
  change ure (fun n:Nat=>algebraMap ExcMod11 (ExcVR two) (n:ExcMod11)) (excVRoot two) p.val=_
  simp only [map_natCast]

theorem exceptionVRRead_root (two : Bool) :
    (exceptionVRRead two).f (exceptionVRootV two)=excVRoot two := by
  rw [exceptionVRRead_shape]
  change ure (fun n:Nat=>(n:ExcVR two)) (excVRoot two) [0,1]=excVRoot two
  simp [ure]

theorem exceptionVZero_sound (two : Bool) (v : ExcVV two) (h : exceptionVZero two v=true) :
    (exceptionVRRead two).f v=0 := by
  rw [exceptionVRRead_shape]
  exact coeffEval_of_zero _ _ _ _ h (fun n hn=>by rw [beq_iff_eq.mp hn,Nat.cast_zero])

theorem exceptionQColV_read (two : Bool) (i : Fin 5) :
    (exceptionVRRead two).f (exceptionQColV two i)=
      exceptionZReadCols (excVRoot two) (exceptionExact two).q i := by
  change (exceptionVRRead two).f
    (horner (exceptionVRootV two) (excCol (exceptionExact two).q i.val))=_
  rw [ProgramMap.horner_map (exceptionVRRead two),exceptionVRRead_root]
  exact (ure_horner _ _).symm

abbrev exceptionQInv (two : Bool) := (exceptionVRRead two).f (exceptionQInvV two)

theorem exceptionQLead_sound (two : Bool) (h : exceptionQLeadPassed two=true) :
    exceptionQInv two*exceptionZReadCols (excVRoot two) (exceptionExact two).q (Fin.last 4)=1 := by
  let f := exceptionVRRead two
  have e := congrArg (ure (fun n:Nat=>(n:ExcVR two)) (excVRoot two)) (beq_iff_eq.mp h)
  have z : ((numR 0:Nat):ExcVR two)=0 := by change ((0:Nat):ExcVR two)=0; exact Nat.cast_zero
  rw [read_fill _ z,read_fill _ z,←exceptionVRRead_shape,←exceptionVRRead_shape,f.mul,f.num] at e
  rw [exceptionQColV_read] at e
  simpa only [native_num,Nat.cast_one] using e

abbrev ExcZPoly (two : Bool) :=
  normalPolynomial (exceptionVRRead two) (exceptionQColV two) (exceptionQInvV two)
abbrev ExcZR (two : Bool) := MonicQuotient.Q (ExcZPoly two)
abbrev excZRoot (two : Bool) := MonicQuotient.root (ExcZPoly two)
abbrev excVZ (two : Bool) := algebraMap (ExcVR two) (ExcZR two) (excVRoot two)

local instance (two : Bool) : Arithmetic (ExcZV two) := exceptionZArith two
local instance (two : Bool) : Arithmetic (ExcZR two) := ringArith (ExcZR two)

def exceptionZRRead (two : Bool) (h : exceptionQLeadPassed two=true) : ProgramMap (ExcZV two) (ExcZR two) :=
  normalizedRead (exceptionVRRead two) (exceptionQColV two) (exceptionQInvV two)
    (exceptionVZero two) (exceptionVZero_sound two)
    (by rw [ProgramMap.mul,exceptionQColV_read]; exact exceptionQLead_sound two h)

def exceptionZBase (two : Bool) : ProgramMap (ExcVV two) (ExcZR two) :=
  embedProgram (exceptionVRRead two) (algebraMap (ExcVR two) (ExcZR two))

theorem exceptionZRRead_shape (two : Bool) (h : exceptionQLeadPassed two=true) (p : ExcZV two) :
    (exceptionZRRead two h).f p=ure (exceptionZBase two).f (excZRoot two) p.val := rfl

theorem exceptionZRRead_Z (two : Bool) (h : exceptionQLeadPassed two=true) :
    (exceptionZRRead two h).f (exceptionZRootV two)=excZRoot two := by
  rw [exceptionZRRead_shape]
  change ure (exceptionZBase two).f (excZRoot two) [numR 0,numR 1]=_
  simp [ure,ProgramMap.num]

theorem exceptionZRRead_V (two : Bool) (h : exceptionQLeadPassed two=true) :
    (exceptionZRRead two h).f (exceptionVPromoted two)=excVZ two := by
  rw [exceptionZRRead_shape]
  change ure (exceptionZBase two).f (excZRoot two) [exceptionVRootV two]=_
  have f : (exceptionZBase two).f (exceptionVRootV two)=excVZ two :=
    congrArg (algebraMap (ExcVR two) (ExcZR two)) (exceptionVRRead_root two)
  simp [ure,f]

def exceptionZPadRead (two : Bool) (rows : List (List Nat)) : ExcZR two :=
  ure (fun p=>algebraMap (ExcVR two) (ExcZR two)
    (ure (fun n:Nat=>(n:ExcVR two)) (excVRoot two) p)) (excZRoot two) rows

theorem exceptionZPad_read (two : Bool) (h : exceptionQLeadPassed two=true) (p : ExcZV two) :
    exceptionZPadRead two (exceptionZPad two p)=(exceptionZRRead two h).f p := by
  unfold exceptionZPadRead exceptionZPad
  rw [ure_map_comp]
  let f : List Nat→ExcZR two := fun p=>algebraMap (ExcVR two) (ExcZR two)
    (ure (fun n:Nat=>(n:ExcVR two)) (excVRoot two) p)
  have k (x : ExcVV two) : f (fill x)=(exceptionZBase two).f x := by
    change algebraMap (ExcVR two) (ExcZR two)
      (ure (fun n:Nat=>(n:ExcVR two)) (excVRoot two) (fill x))=_
    have z : ((numR 0:Nat):ExcVR two)=0 := by change ((0:Nat):ExcVR two)=0; exact Nat.cast_zero
    rw [read_fill _ z,←exceptionVRRead_shape]
    rfl
  change ure (fun x=>f (fill x)) (excZRoot two) (fill p)=_
  rw [show (fun x=>f (fill x))=(exceptionZBase two).f from funext k,
    read_fill _ (by simp [ProgramMap.num]),exceptionZRRead_shape]

theorem exceptionDVal_read (two : Bool) (h : exceptionQLeadPassed two=true) :
    (exceptionZRRead two h).f (exceptionDVal two)=coeffBiv (excVZ two) (excZRoot two) (exceptionExact two).d := by
  change (exceptionZRRead two h).f (bihorner (exceptionVPromoted two) (exceptionZRootV two)
    (exceptionExact two).d)=_
  rw [ProgramMap.bihorner_map,exceptionZRRead_Z,exceptionZRRead_V,coeffBivMap_apply]
  exact (ure_bihorner _ _ _).symm

def exceptionFixedCast {R : Type*} [CommRing R] (two : Bool) : R := (exceptionExact two).tag

def exceptionResidueN (two rear : Bool) : ExcZR two :=
  let z := excZRoot two
  let v := excVZ two
  let d : ExcZR two := exceptionFixedCast two
  if rear then exceptionRank z v d else exceptionRank z d v

theorem exceptionNVal_read (two rear : Bool) (h : exceptionQLeadPassed two=true) :
    (exceptionZRRead two h).f (exceptionNVal two rear)=exceptionResidueN two rear := by
  have castTag : (↑(Int.ofNat (exceptionExact two).tag):ExcZR two)=
      (↑(exceptionExact two).tag:ExcZR two) := Int.cast_natCast _
  unfold exceptionNVal exceptionResidueN
  cases rear <;> simp only [Bool.false_eq_true,↓reduceIte,exceptionTapeRankShared_eq,
    exceptionTapeRank_read,exceptionZRRead_V,exceptionZRRead_Z,exceptionFixedCast,numR,
    ProgramMap.int,castTag]

theorem exceptionUnit_sound (two rear : Bool) (h : exceptionQLeadPassed two=true)
    (hU : exceptionUnitPassed two rear=true) :
    ∃ d n : ExcZR two,
      coeffBiv (excVZ two) (excZRoot two) (exceptionExact two).d*d+
        exceptionResidueN two rear*n=1 := by
  let f := exceptionZRRead two h
  have e := congrArg (exceptionZPadRead two) (beq_iff_eq.mp hU)
  rw [exceptionZPad_read two h,exceptionZPad_read two h,f.add,f.mul,f.mul,
    exceptionDVal_read,exceptionNVal_read,f.num] at e
  exact ⟨f.f (exceptionDInvV two rear),f.f (exceptionNInvV two rear),
    by simpa only [native_num,Nat.cast_one] using e⟩

structure AAExcResidueFacts (two : Bool) : Prop where
  lead : exceptionQInv two*exceptionZReadCols (excVRoot two) (exceptionExact two).q (Fin.last 4)=1
  units : ∀ rear, ∃ d n : ExcZR two,
    coeffBiv (excVZ two) (excZRoot two) (exceptionExact two).d*d+
      exceptionResidueN two rear*n=1

theorem exceptionResidue_sound (two : Bool) (h : exceptionResiduePassed two=true) :
    AAExcResidueFacts two := by
  simp only [exceptionResiduePassed,Bool.and_eq_true] at h
  refine ⟨exceptionQLead_sound two h.1,?_⟩
  intro rear
  cases rear
  · exact exceptionUnit_sound two false h.1 h.2.1
  · exact exceptionUnit_sound two true h.1 h.2.2

#print axioms exceptionResidue_sound
end
end RKResearch.Certified.MixedResidue.AAFour
end
