module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityClock
import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The original normalized reciprocal clock has a unit opposite
leading coefficient at reciprocal zero, in the chosen orientation.
Only the nineteen diagonal/triangle corner entries are read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial RegularClock

theorem archive_infinity_top_check :
    FrontClock.tensorDoubleTop 42 (559:ZMod 1031) 18 SymmetricSource.coefficients=79 := by decide

theorem archive_infinity_top_mod_1031 :
    (archiveInfinityS (0:ZMod 1031) 559).coeff 18=79 :=
  (archive_infinity_S_top_zero (559:ZMod 1031)).2.trans archive_infinity_top_check

variable {R : Type*} [CommRing R]

theorem archive_infinity_top_in_extension (j : ZMod 1031→+*R) :
    (archiveInfinityS (0:R) 559).coeff 18=79 := by
  have j0 : j (0:ZMod 1031)=0 := map_zero j
  have j559 : j (559:ZMod 1031)=(559:R) := by
    change j ((559:ℕ):ZMod 1031)=((559:ℕ):R)
    exact map_natCast j 559
  have j79 : j (79:ZMod 1031)=(79:R) := by
    change j ((79:ℕ):ZMod 1031)=((79:ℕ):R)
    exact map_natCast j 79
  calc
    _=((archiveInfinityS (0:ZMod 1031) 559).map j).coeff 18 := by
      rw [archive_infinity_S_map,j0,j559]
    _=j ((archiveInfinityS (0:ZMod 1031) 559).coeff 18) := by rw [coeff_map]
    _=_ := by rw [archive_infinity_top_mod_1031,j79]

theorem archive_infinity_top_nonzero [Nontrivial R] (j : ZMod 1031→+*R) :
    (archiveInfinityS (0:R) 559).coeff 18≠0 := by
  rw [archive_infinity_top_in_extension j]
  have prod : (79:ZMod 1031)*770=1 := by decide
  have live : (79:R)*770=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg j prod
  intro z
  rw [z,zero_mul] at live
  exact zero_ne_one live

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
