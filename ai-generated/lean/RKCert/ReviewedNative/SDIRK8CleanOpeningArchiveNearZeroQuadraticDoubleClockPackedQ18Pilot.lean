module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedTrace

@[expose] public section

/-! One signed modular atom from its original six slots.
The closed check is in the integers. The separate cast
never normalizes a ZMod expression on an original tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticDoublePackedQ18Pilot : ℤ :=
  0xa34b54c70a4c33b1f24b2e11d973743a562c7cc9b8403d45061632ec8d563784d8842ed057a75f07a1c484f2794e0e2a03bcd9d352e625fa02226181fd375673f38231cfcaa75aaae2fce8dd2b618c74323795b762eeae4ad8ce2b70ba1ca3ba49f9ae5e8802e2911ea76e6ec70ebb2d5e70a5c1c6bcc7bc8cb030e872cc28c5082187d7cf32eb36799487d906f93fa00cf7b8793921e3c3ed0ffa78148bece3b06348fbbdc2eb402c8a415b03bfb0401

theorem quadratic_double_packed_q18_pilot_check :
    IntegerPolyRootReplay.eval (quadraticDoubleHigh18.take 6) (quadraticDoublePackedRadix:ℤ)-
      quadraticDoublePackedQ18Pilot=-((quadraticDoublePackedRadix:ℤ)^6) := by
  decide

private theorem double_packed_q18_sub_emod (d m : ℤ) (h : d=-m) : d%m=0 :=
  (congrArg (fun x : ℤ => x%m) h).trans
    (Int.dvd_iff_emod_eq_zero.mp (dvd_neg.mpr (dvd_refl m)))

theorem quadratic_double_packed_q18_pilot_read :
    IntegerPolyRootReplay.eval (quadraticDoubleHigh18.take 6) quadraticDoublePackedTime=
      (quadraticDoublePackedQ18Pilot:QuadraticDoublePackedRing) :=
  quadratic_double_packed_atom_of_emod quadraticDoublePackedRadix quadraticDoubleHigh18
    quadraticDoublePackedQ18Pilot (double_packed_q18_sub_emod _ _ quadratic_double_packed_q18_pilot_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
