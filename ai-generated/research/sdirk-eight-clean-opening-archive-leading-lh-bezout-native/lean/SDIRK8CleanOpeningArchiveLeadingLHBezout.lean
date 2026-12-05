module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingLHBezoutData
public import RKCert.ReviewedNative.IntegerChunkedBezout
import Mathlib.Algebra.GroupWithZero.NeZero

@[expose] public section

/-! A single packed exact integer identity proves coprimality of
the two receipt lists. This does not itself identify either list
with an actual tableau equation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open IntegerPolyRootReplay

set_option maxRecDepth 2048 in
theorem lh_bezout_check :
    Chunked.check lhBase 1031 aBlocks lBlocks bBlocks hBlocks carryBlocks=true := by decide

variable {R : Type*} [CommRing R]

theorem receipt_lh_bezout (g : R) (hp : (1031:R)=0) :
    eval aBlocks.flatten g*eval lBlocks.flatten g+
      eval bBlocks.flatten g*eval hBlocks.flatten g=1 := by
  have h:=Chunked.correct g lh_bezout_check
  simpa only [Int.cast_ofNat,hp,zero_mul,zero_add] using h

theorem receipt_lh_no_common_root [Nontrivial R] (g : R) (hp : (1031:R)=0) :
    ¬(eval lBlocks.flatten g=0 ∧ eval hBlocks.flatten g=0) := by
  intro h
  have eq:=receipt_lh_bezout g hp
  have impossible : (0:R)=1 := by simpa only [h.1,h.2,mul_zero,add_zero] using eq
  exact zero_ne_one impossible

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
