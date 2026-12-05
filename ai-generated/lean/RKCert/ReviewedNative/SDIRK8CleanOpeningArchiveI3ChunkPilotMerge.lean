module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3ChunkPilot

@[expose] public section

/-! The range union is structural: no numerical check is
run here, and the start and length of each range are explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples

theorem incidence_next_thirtytwo : incidenceChunk 8 32=true := by
  have first : incidenceChunk 8 16=true :=
    incidence_chunk_append (lo:=8) (m:=8) (n:=8) incidence_chunk_008 incidence_chunk_016
  have more : incidenceChunk 8 24=true :=
    incidence_chunk_append (lo:=8) (m:=16) (n:=8) first incidence_chunk_024
  exact incidence_chunk_append (lo:=8) (m:=24) (n:=8) more incidence_chunk_032

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
