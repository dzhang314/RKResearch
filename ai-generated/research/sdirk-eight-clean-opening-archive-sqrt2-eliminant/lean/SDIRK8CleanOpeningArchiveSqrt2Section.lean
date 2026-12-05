module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import Mathlib.NumberTheory.Zsqrtd.Basic

@[expose] public section

/-! Keep the opposite variable while reducing the base
opening 1+√2 and diagonal g at the configured test section.
This is a polynomial map, not a reduction of a tableau. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
open Polynomial

abbrev Base := Zsqrtd 2

def firstOpening : Base := 1+Zsqrtd.sqrtd

def residueRoot : {r : ZMod 1031 // r*r=(2:ℤ)} :=
  ⟨558,by decide⟩

noncomputable def residue : Base→+*ZMod 1031 :=
  Zsqrtd.lift (d:=2) residueRoot

theorem residue_firstOpening : residue firstOpening=(559:ZMod 1031) := by
  have h : residue (Zsqrtd.sqrtd : Base)=(558:ZMod 1031) := by
    simp only [residue,Zsqrtd.lift_apply_apply,Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,
      Int.cast_zero,Int.cast_one,one_mul,zero_add,residueRoot]
  have e : residue firstOpening=(1:ZMod 1031)+558 := by
    rw [firstOpening,map_add,map_one,h]
  exact e.trans (by decide)

noncomputable def atOne : Base[X]→+*ZMod 1031 :=
  eval₂RingHom residue 1

noncomputable def symbolicS : (Base[X])[X] :=
  archiveOppositeS (X:Base[X]) (C firstOpening)

noncomputable def symbolicI3 : (Base[X])[X] :=
  archiveOppositeI3 (X:Base[X]) (C firstOpening)

theorem sqrt2_g1_section :
    symbolicS.map atOne=archiveOppositeS (1:ZMod 1031) 559 ∧
      symbolicI3.map atOne=archiveOppositeI3 (1:ZMod 1031) 559 :=
  archive_opposite_section_1031 residue firstOpening residue_firstOpening

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
