module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedRowRetarget
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedQ16One

@[expose] public section

/-! The other images retain the same actual q17/q16 source
atoms. Only the two affine images, seed residue, row hops and
outer step can change. No residue is asserted here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock

theorem quadratic_double_packed_x_of_remainder (a b x : ℤ)
    (h : quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=x) :
    quadraticDoubleZeroImageX (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(x:QuadraticDoublePackedRing) := by
  have e := quadratic_double_zmod_of_remainder quadraticDoublePackedModulus
    (quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)) x h
  simpa only [quadraticDoubleZeroImageX,quadraticDoublePackedTime,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast] using e

theorem quadratic_double_packed_y_of_remainder (a b y : ℤ)
    (h : quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=y) :
    quadraticDoubleZeroImageY (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(y:QuadraticDoublePackedRing) := by
  have e := quadratic_double_zmod_of_remainder quadraticDoublePackedModulus
    (quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)) y h
  simpa only [quadraticDoubleZeroImageY,quadraticDoublePackedTime,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_one,Int.cast_natCast] using e

theorem quadratic_double_packed_q16_seed_of_retarget (a b x y h : ℤ)
    (hx : quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=x)
    (hy : quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=y)
    (hh : (2*quadraticDoublePackedSeedOneP+x*quadraticDoublePackedSeedOneQ+
      y*quadraticDoublePackedQ18Pilot)%(quadraticDoublePackedModulus:ℤ)=h) :
    quadraticDoubleZeroImageSeed (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(h:QuadraticDoublePackedRing) :=
  quadratic_double_packed_seed_of_summaries a b x y quadraticDoublePackedSeedOneP
    quadraticDoublePackedSeedOneQ (-1) 0 h hx hy quadratic_double_packed_seed_one_q17_first
    quadratic_double_packed_seed_one_q17_second hh

theorem quadratic_double_packed_q16_tail_of_retarget (a b x y h o : ℤ) (values : List ℤ)
    (hx : quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=x)
    (hy : quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=y)
    (hh : (2*quadraticDoublePackedSeedOneP+x*quadraticDoublePackedSeedOneQ+
      y*quadraticDoublePackedQ18Pilot)%(quadraticDoublePackedModulus:ℤ)=h)
    (hr : QuadraticDoublePackedRowHopsFit x 0 2 quadraticDoublePackedQ16OneCells values)
    (ho : (quadraticDoublePackedRowHead 0 (quadraticDoublePackedRowRetarget quadraticDoublePackedQ16OneCells values)+y*h)%
      (quadraticDoublePackedModulus:ℤ)=o) :
    quadraticDoubleZeroImageTail (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(o:QuadraticDoublePackedRing) := by
  have ex := quadratic_double_packed_x_of_remainder a b x hx
  have ey := quadratic_double_packed_y_of_remainder a b y hy
  have eh := quadratic_double_packed_q16_seed_of_retarget a b x y h hx hy hh
  have f := quadratic_double_packed_row_retarget_fit quadraticDoublePackedSeedOneX 0 x 0
    quadratic_double_packed_q16_one_cells hr
  have er := quadratic_double_packed_full_row_read x f
  rw [quadratic_double_zero_image_tail_step,ex,ey,er,eh]
  exact quadratic_double_packed_outer_step y
    (quadraticDoublePackedRowHead 0 (quadraticDoublePackedRowRetarget quadraticDoublePackedQ16OneCells values))
    h o ho

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
