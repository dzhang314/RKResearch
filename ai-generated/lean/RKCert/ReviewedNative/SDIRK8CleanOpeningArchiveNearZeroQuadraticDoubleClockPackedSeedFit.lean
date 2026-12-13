module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedBlock
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedQ18Pilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockZeroImageSeed

@[expose] public section

/-! Conditional first real block. The original q18 residue
is imported, not redone. Only two new atoms, two affine
weights and one seed summary are needed for any one sign. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

private theorem double_packed_seed_x (a b x : ℤ)
    (hx : quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=x) :
    quadraticDoubleZeroImageX (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(x:QuadraticDoublePackedRing) := by
  have e := quadratic_double_zmod_of_remainder quadraticDoublePackedModulus
    (quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)) x hx
  simpa only [quadraticDoubleZeroImageX,quadraticDoublePackedTime,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast] using e

private theorem double_packed_seed_y (a b y : ℤ)
    (hy : quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=y) :
    quadraticDoubleZeroImageY (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(y:QuadraticDoublePackedRing) := by
  have e := quadratic_double_zmod_of_remainder quadraticDoublePackedModulus
    (quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)) y hy
  simpa only [quadraticDoubleZeroImageY,quadraticDoublePackedTime,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_one,Int.cast_natCast] using e

theorem quadratic_double_packed_seed_of_summaries (a b x y p q u v r : ℤ)
    (hx : quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=x)
    (hy : quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)%
      (quadraticDoublePackedModulus:ℤ)=y)
    (hp : IntegerPolyRootReplay.eval (quadraticDoubleHigh17First.take 6) (quadraticDoublePackedRadix:ℤ)-p=
      (quadraticDoublePackedRadix:ℤ)^6*u)
    (hq : IntegerPolyRootReplay.eval (quadraticDoubleHigh17Second.take 6) (quadraticDoublePackedRadix:ℤ)-q=
      (quadraticDoublePackedRadix:ℤ)^6*v)
    (he : (2*p+x*q+y*quadraticDoublePackedQ18Pilot)%(quadraticDoublePackedModulus:ℤ)=r) :
    quadraticDoubleZeroImageSeed (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(r:QuadraticDoublePackedRing) := by
  have ex := double_packed_seed_x a b x hx
  have ey := double_packed_seed_y a b y hy
  have ep := quadratic_double_packed_atom_of_carry quadraticDoubleHigh17First p u hp
  have eq := quadratic_double_packed_atom_of_carry quadraticDoubleHigh17Second q v hq
  have h := quadratic_double_zero_image_seed_of_atoms (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
    quadraticDoublePackedTime (p:QuadraticDoublePackedRing) (q:QuadraticDoublePackedRing)
    (quadraticDoublePackedQ18Pilot:QuadraticDoublePackedRing) ep eq quadratic_double_packed_q18_pilot_read
  calc
    _=_ := h
    _=2*(p:QuadraticDoublePackedRing)+(x:QuadraticDoublePackedRing)*(q:QuadraticDoublePackedRing)+
        (y:QuadraticDoublePackedRing)*(quadraticDoublePackedQ18Pilot:QuadraticDoublePackedRing) := by rw [ex,ey]
    _=_ := by
      have e := quadratic_double_zmod_of_remainder quadraticDoublePackedModulus
        (2*p+x*q+y*quadraticDoublePackedQ18Pilot) r he
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
