module
public import SDIRKSevenThirdResidueProgram
public import SDIRKSevenThirdSpectralRead
public import SDIRKSevenNormalizedVectorSound
public import SDIRKSevenAAJointProjection
public import SDIRKSevenFractionalRootStage

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant
open TowerVector
open Polynomial

noncomputable section
set_option linter.style.haveILetI false

def thirdFCol {R : Type*} [CommRing R] (u : R) (i : Fin 31) : R :=
  (readZColumn thirdFTerms i.val).eval₂ (Int.castRingHom R) u

theorem thirdFCol_map {R T : Type*} [CommRing R] [CommRing T]
    (h : R→+*T) (u : R) (i : Fin 31) : h (thirdFCol u i)=thirdFCol (h u) i := by
  unfold thirdFCol
  rw [hom_eval₂]
  congr 1
  ext n
  exact map_intCast h n

theorem thirdFCol_eval {R : Type*} [CommRing R] (z u : R) :
    (finitePolynomial (thirdFCol u)).eval z=coeffBiv z u thirdFTerms := by
  rw [←eval₂_id,finitePolynomial_eval₂]
  simp only [RingHom.id_apply]
  unfold thirdFCol
  have all : thirdFTerms.all (fun r => decide (r.length≤31))=true := by decide
  rw [sum_transpose_tape 31 _ u z (fun r hr=>of_decide_eq_true (List.all_eq_true.mp all r hr))]
  rfl

abbrev Mod149 := ZMod 149
local instance : Arithmetic Nat := mod149Scalar
local instance : Arithmetic Mod149 := ringArith Mod149

theorem third_mod149_nat_cast (n : Nat) : ((n%149:Nat):Mod149)=(n:Mod149) := ZMod.natCast_mod n 149

def thirdModRead : @ProgramMap Nat Mod149 mod149Scalar (ringArith Mod149) where
  f := fun n=>(n:Mod149)
  int := cast_fromInt (RingHom.id Mod149) (by decide : 0<149)
  add := fun a b=>(third_mod149_nat_cast (a+b)).trans (Nat.cast_add a b)
  mul := fun a b=>(third_mod149_nat_cast (a*b)).trans (Nat.cast_mul a b)
  neg := fun a=>(cast_fromInt (RingHom.id Mod149) (by decide : 0<149) (-(Int.ofNat a))).trans (by simp)
  inv := fun _=>Nat.cast_zero

abbrev ThirdUPoly := normalPolynomial thirdModRead thirdHNat thirdHInv
abbrev ThirdURing := MonicQuotient.Q ThirdUPoly
abbrev thirdURoot := MonicQuotient.root ThirdUPoly
local instance : Arithmetic ThirdURing := ringArith ThirdURing
local instance : Arithmetic ThirdUV := thirdUOps

theorem thirdHLead_checked :
    thirdModRead.f (thirdHInv*thirdHNat (Fin.last 3))=1 := by decide

def thirdURead : @ProgramMap ThirdUV ThirdURing thirdUOps (ringArith ThirdURing) :=
  normalizedRead thirdModRead thirdHNat thirdHInv (·==0)
    (fun x hx=>by
      change (x:Mod149)=0
      rw [beq_iff_eq.mp hx,Nat.cast_zero]) thirdHLead_checked

theorem thirdURead_shape (x : ThirdUV) :
    thirdURead.f x=ure (fun n:Nat=>(n:ThirdURing)) thirdURoot x.val := by
  change ure (fun n:Nat=>algebraMap Mod149 ThirdURing (n:Mod149)) thirdURoot x.val=_
  simp only [map_natCast]

theorem thirdURead_root : thirdURead.f thirdURootV=thirdURoot := by
  rw [thirdURead_shape]
  change ure (fun n:Nat=>(n:ThirdURing)) thirdURoot [0,1]=thirdURoot
  simp [ure]

theorem thirdUZero_sound (x : ThirdUV) (hx : thirdUZero x=true) : thirdURead.f x=0 := by
  rw [thirdURead_shape]
  exact coeffEval_of_zero _ _ _ _ hx (fun n hn=>by rw [beq_iff_eq.mp hn,Nat.cast_zero])

theorem thirdFColV_read (i : Fin 31) : thirdURead.f (thirdFColV i)=thirdFCol thirdURoot i := by
  change thirdURead.f (horner thirdURootV (thirdFRow i.val))=_
  rw [ProgramMap.horner_map thirdURead,thirdURead_root]
  unfold thirdFCol readZColumn thirdFRow
  rw [polyList_eval]
  exact (ure_horner _ _).symm

abbrev thirdFInv := thirdURead.f thirdFInvV

theorem thirdFLead_sound (ok : thirdFLeadPassed=true) :
    thirdFInv*thirdFCol thirdURoot (Fin.last 30)=1 := by
  have h := congrArg (ure (fun n : Nat=>(n:ThirdURing)) thirdURoot) (beq_iff_eq.mp ok)
  have n0 : ((numR 0:Nat):ThirdURing)=0 := by change ((0:Nat):ThirdURing)=0; exact Nat.cast_zero
  rw [read_fill _ n0,read_fill _ n0,←thirdURead_shape,←thirdURead_shape,thirdURead.mul,thirdURead.num] at h
  rw [thirdFColV_read] at h
  simpa only [native_num,Nat.cast_one] using h

abbrev ThirdZPoly := normalPolynomial thirdURead thirdFColV thirdFInvV
abbrev ThirdZRing := MonicQuotient.Q ThirdZPoly
abbrev thirdZRoot := MonicQuotient.root ThirdZPoly
abbrev thirdUZ := algebraMap ThirdURing ThirdZRing thirdURoot
local instance : Arithmetic ThirdZRing := ringArith ThirdZRing
local instance : Arithmetic ThirdZV := thirdZOps

def thirdZRead (ok : thirdFLeadPassed=true) : ProgramMap ThirdZV ThirdZRing :=
  normalizedRead thirdURead thirdFColV thirdFInvV thirdUZero thirdUZero_sound
    (by rw [thirdURead.mul,thirdFColV_read]; exact thirdFLead_sound ok)

def thirdZBase : ProgramMap ThirdUV ThirdZRing :=
  embedProgram thirdURead (algebraMap ThirdURing ThirdZRing)

theorem thirdZRead_shape (ok : thirdFLeadPassed=true) (x : ThirdZV) :
    (thirdZRead ok).f x=ure thirdZBase.f thirdZRoot x.val := rfl

theorem thirdZRead_Z (ok : thirdFLeadPassed=true) : (thirdZRead ok).f thirdZRootV=thirdZRoot := by
  rw [thirdZRead_shape]
  change ure thirdZBase.f thirdZRoot [numR 0,numR 1]=thirdZRoot
  simp [ure,thirdZBase.num]

theorem thirdZRead_U (ok : thirdFLeadPassed=true) : (thirdZRead ok).f thirdZU0=thirdUZ := by
  rw [thirdZRead_shape]
  change ure thirdZBase.f thirdZRoot [thirdURootV]=_
  have h : thirdZBase.f thirdURootV=thirdUZ :=
    congrArg (algebraMap ThirdURing ThirdZRing) thirdURead_root
  simp [ure,h]

def thirdZPadRead (r : List (List Nat)) : ThirdZRing :=
  ure (fun row=>algebraMap ThirdURing ThirdZRing
    (ure (fun n:Nat=>(n:ThirdURing)) thirdURoot row)) thirdZRoot r

theorem thirdZPad_read (ok : thirdFLeadPassed=true) (x : ThirdZV) :
    thirdZPadRead (thirdZPad x)=(thirdZRead ok).f x := by
  unfold thirdZPadRead thirdZPad
  rw [ure_map_comp]
  let readRow : List Nat→ThirdZRing := fun row=>algebraMap ThirdURing ThirdZRing
    (ure (fun n:Nat=>(n:ThirdURing)) thirdURoot row)
  have h (v : ThirdUV) : readRow (fill v)=thirdZBase.f v := by
    change algebraMap ThirdURing ThirdZRing
      (ure (fun n:Nat=>(n:ThirdURing)) thirdURoot (fill v))=_
    have z : ((numR 0:Nat):ThirdURing)=0 := by change ((0:Nat):ThirdURing)=0; exact Nat.cast_zero
    rw [read_fill _ z,←thirdURead_shape]
    rfl
  change ure (fun v=>readRow (fill v)) thirdZRoot (fill x)=_
  rw [show (fun v=>readRow (fill v))=thirdZBase.f from funext h,read_fill _ (by simp [thirdZBase.num]),
    thirdZRead_shape]

def thirdDet {R : Type*} [CommRing R] (z u : R) (t : Fin 4→BivCoeff) : R :=
  cubicBezoutDet (fun i=>coeffBiv z u (thirdQTerms i))
    (fun i=>coeffBiv z u (t i))

theorem thirdGValue_read (ok : thirdFLeadPassed=true) (t : Fin 4→BivCoeff) :
    (thirdZRead ok).f (thirdGValue t)=thirdDet thirdZRoot thirdUZ t := by
  let e := thirdZRead ok
  have h (q : BivCoeff) : e.f (bihorner thirdZRootV thirdZU0 q)=coeffBiv thirdZRoot thirdUZ q := by
    rw [ProgramMap.bihorner_map e,show e.f thirdZRootV=_ from thirdZRead_Z ok,
      show e.f thirdZU0=_ from thirdZRead_U ok,coeffBivMap_apply]
    exact (ure_bihorner _ _ _).symm
  change e.f (primaryDet (fun i=>bihorner thirdZRootV thirdZU0 (thirdQTerms i))
    (fun i=>bihorner thirdZRootV thirdZU0 (t i)))=_
  rw [primaryDet_map e]
  simp_rw [h]
  rw [primaryDet_ring]
  rfl

theorem thirdGUnit_sound (ok : thirdFLeadPassed=true) (t : Fin 4→BivCoeff) (i : List (List Nat))
    (h : thirdGUnitPassed t i=true) : IsUnit (thirdDet thirdZRoot thirdUZ t) := by
  have e := congrArg thirdZPadRead (beq_iff_eq.mp h)
  rw [thirdZPad_read ok,thirdZPad_read ok,(thirdZRead ok).mul,thirdGValue_read,(thirdZRead ok).num] at e
  refine isUnit_iff_exists_inv.mpr ⟨(thirdZRead ok).f (thirdZOF i),?_⟩
  simpa only [native_num,Nat.cast_one] using e

structure AAThirdResidueFacts : Prop where
  lead : thirdFInv*thirdFCol thirdURoot (Fin.last 30)=1
  ratio : IsUnit (thirdDet thirdZRoot thirdUZ thirdRank2Terms)
  double : IsUnit (thirdDet thirdZRoot thirdUZ thirdCubicTerms)

theorem thirdResidue_sound (h : thirdResiduePassed=true) : AAThirdResidueFacts := by
  simp only [thirdResiduePassed,Bool.and_eq_true] at h
  exact ⟨thirdFLead_sound h.1,thirdGUnit_sound h.1 _ _ h.2.1,
    thirdGUnit_sound h.1 _ _ h.2.2⟩

#print axioms thirdResidue_sound
#print axioms thirdFCol_eval

end
end RKResearch.Certified.MixedResidue.AAFour
end
