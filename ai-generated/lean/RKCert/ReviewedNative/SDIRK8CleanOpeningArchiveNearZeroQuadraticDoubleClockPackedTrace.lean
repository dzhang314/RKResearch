module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockZeroImageRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTerminalNorm
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Fixed modulus for one signed rail, keeping the four
actual image residues as a premise. The only cancellation
is by the named unit four. Nothing is divided by the radix. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticDoublePackedRadix : ℕ := 23^52
def quadraticDoublePackedModulus : ℕ := quadraticDoublePackedRadix^6
abbrev QuadraticDoublePackedRing := ZMod quadraticDoublePackedModulus
def quadraticDoublePackedTime : QuadraticDoublePackedRing := (quadraticDoublePackedRadix : QuadraticDoublePackedRing)

theorem quadratic_double_packed_time_nil :
    quadraticDoublePackedTime^6=0 := by
  change ((quadraticDoublePackedRadix:QuadraticDoublePackedRing)^6)=0
  rw [←Nat.cast_pow]
  exact ZMod.natCast_self quadraticDoublePackedModulus

theorem quadratic_double_packed_four_unit : IsUnit (4:QuadraticDoublePackedRing) := by
  have h : Nat.Coprime 4 quadraticDoublePackedModulus :=
    ((by decide : Nat.Coprime 4 23).pow_right 52).pow_right 6
  have w := (ZMod.isUnit_iff_coprime 4 quadraticDoublePackedModulus).mpr h
  simpa only [Nat.cast_ofNat] using w

private theorem double_packed_eval_cast (B : ℕ) (p : ZP) :
    (Int.castRingHom (ZMod (B^6))) (IntegerPolyRootReplay.eval p (B:ℤ))=
      IntegerPolyRootReplay.eval p (B:ZMod (B^6)) := by
  have h := IntegerPolyRootReplay.Kronecker.map_horner (Int.castRingHom (ZMod (B^6))) (B:ℤ) p
  simpa only [Int.coe_castRingHom,Int.cast_natCast] using h

/-- A local integer residue check can bind any chosen small
original atom. No evaluation in a nested model is involved. -/
theorem quadratic_double_packed_atom_of_emod (B : ℕ) (p : ZP) (r : ℤ)
    (h : (IntegerPolyRootReplay.eval (p.take 6) (B:ℤ)-r)%((B:ℤ)^6)=0) :
    IntegerPolyRootReplay.eval (p.take 6) (B:ZMod (B^6))=(r:ZMod (B^6)) := by
  let d := IntegerPolyRootReplay.eval (p.take 6) (B:ℤ)-r
  have hd : (↑(B^6):ℤ)∣d := by
    rw [Nat.cast_pow]
    exact Int.dvd_iff_emod_eq_zero.mpr h
  have e : (Int.castRingHom (ZMod (B^6))) d=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd d (B^6)).mpr hd
  change (Int.castRingHom (ZMod (B^6)))
    (IntegerPolyRootReplay.eval (p.take 6) (B:ℤ)-r)=0 at e
  rw [map_sub,double_packed_eval_cast,Int.coe_castRingHom] at e
  exact sub_eq_zero.mp e

private theorem double_packed_eval_emod (B : ℕ) (p q : ZP)
    (h : IntegerPolyRootReplay.eval p (B:ZMod (B^6))=IntegerPolyRootReplay.eval q (B:ZMod (B^6))) :
    (IntegerPolyRootReplay.eval p (B:ℤ)-IntegerPolyRootReplay.eval q (B:ℤ))%((B:ℤ)^6)=0 := by
  let d := IntegerPolyRootReplay.eval p (B:ℤ)-IntegerPolyRootReplay.eval q (B:ℤ)
  have e : (Int.castRingHom (ZMod (B^6))) d=0 := by
    change (Int.castRingHom (ZMod (B^6))) (IntegerPolyRootReplay.eval p (B:ℤ)-
      IntegerPolyRootReplay.eval q (B:ℤ))=0
    rw [map_sub,double_packed_eval_cast,double_packed_eval_cast,h,sub_self]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd d (B^6)).mp e
  exact Int.dvd_iff_emod_eq_zero.mp (by simpa only [Nat.cast_pow] using hd)

theorem quadratic_double_packed_image_trace (a b : QuadraticDoublePackedRing) (ha : a^2=2) (hb : b^2=3) :
    quadraticDoubleZeroImageSum a b quadraticDoublePackedTime=
      4*IntegerPolyRootReplay.eval quadraticDoubleTerminalZeroR quadraticDoublePackedTime :=
  quadratic_double_zero_image_trace a b quadraticDoublePackedTime ha hb quadratic_double_packed_time_nil

/-- This consumes only the real rail of sample zero. The
hypothesis is the full six-slot residue of the sum, not just
an agreement of a top digit or of any high-band slice. -/
theorem quadratic_double_terminal_zero_r_of_packed_images (a b : QuadraticDoublePackedRing)
    (ha : a^2=2) (hb : b^2=3)
    (h : quadraticDoubleZeroImageSum a b quadraticDoublePackedTime=
      4*IntegerPolyRootReplay.eval quadraticDoubleTerminalRefZeroR quadraticDoublePackedTime) :
    (quadraticDoubleLiteralTerminalTape 0 (5:Fin 6)).r=quadraticDoubleRefZero.r := by
  have e : IntegerPolyRootReplay.eval quadraticDoubleTerminalZeroR quadraticDoublePackedTime=
      IntegerPolyRootReplay.eval quadraticDoubleTerminalRefZeroR quadraticDoublePackedTime :=
    quadratic_double_packed_four_unit.mul_left_cancel ((quadratic_double_packed_image_trace a b ha hb).symm.trans h)
  have w := double_packed_eval_emod quadraticDoublePackedRadix
    quadraticDoubleTerminalZeroR quadraticDoubleTerminalRefZeroR e
  exact quadratic_double_terminal_zero_r_of_packed quadraticDoublePackedRadix
    quadratic_double_terminal_zero_r_radix_small w

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
