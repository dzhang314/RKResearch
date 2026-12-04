module

public import RKCert.ReviewedNative.SDIRK8FrontSectionNormCircuit

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing Legendre

set_option maxRecDepth 2048 in
theorem norm_check : Chunked.eqCheck packedBase fromParts clockNBlocks=true := by decide

theorem original_norm_value {R : Type*} [CommRing R] [Nontrivial R] (u : R) :
    FullFourth.norm (3:R) u u=IntegerPolyRootReplay.eval clockNBlocks.flatten u := by
  simpa only [native_norm_read] using Chunked.equality u norm_check

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
