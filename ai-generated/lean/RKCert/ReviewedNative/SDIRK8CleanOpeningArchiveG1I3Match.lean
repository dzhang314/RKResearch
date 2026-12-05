module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3ChunkPilotMerge
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Chunk040
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Chunk072
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Chunk104
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Chunk136
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Chunk168
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Chunk200
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Chunk232
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionClockMatch

@[expose] public section

/-! Each sampled value compares the actual omitted-row
incidence with the published arithmetic receipt. Joining the
253 distinct values proves polynomial equality at the fixed
section, and the existing Bézout identity gives coprimality
there. This is a result in (ZMod 1031)[V], not a
characteristic-zero projection or a tableau exclusion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
open Polynomial

theorem incidence_full_grid : incidenceChunk 0 253=true := by
  have h040 : incidenceChunk 0 40=true :=
    incidence_chunk_append (lo:=0) (m:=8) (n:=32) incidence_first_eight incidence_next_thirtytwo
  have h048 : incidenceChunk 0 48=true :=
    incidence_chunk_append (lo:=0) (m:=40) (n:=8) h040 incidence_chunk_040
  have h056 : incidenceChunk 0 56=true :=
    incidence_chunk_append (lo:=0) (m:=48) (n:=8) h048 incidence_chunk_048
  have h064 : incidenceChunk 0 64=true :=
    incidence_chunk_append (lo:=0) (m:=56) (n:=8) h056 incidence_chunk_056
  have h072 : incidenceChunk 0 72=true :=
    incidence_chunk_append (lo:=0) (m:=64) (n:=8) h064 incidence_chunk_064
  have h080 : incidenceChunk 0 80=true :=
    incidence_chunk_append (lo:=0) (m:=72) (n:=8) h072 incidence_chunk_072
  have h088 : incidenceChunk 0 88=true :=
    incidence_chunk_append (lo:=0) (m:=80) (n:=8) h080 incidence_chunk_080
  have h096 : incidenceChunk 0 96=true :=
    incidence_chunk_append (lo:=0) (m:=88) (n:=8) h088 incidence_chunk_088
  have h104 : incidenceChunk 0 104=true :=
    incidence_chunk_append (lo:=0) (m:=96) (n:=8) h096 incidence_chunk_096
  have h112 : incidenceChunk 0 112=true :=
    incidence_chunk_append (lo:=0) (m:=104) (n:=8) h104 incidence_chunk_104
  have h120 : incidenceChunk 0 120=true :=
    incidence_chunk_append (lo:=0) (m:=112) (n:=8) h112 incidence_chunk_112
  have h128 : incidenceChunk 0 128=true :=
    incidence_chunk_append (lo:=0) (m:=120) (n:=8) h120 incidence_chunk_120
  have h136 : incidenceChunk 0 136=true :=
    incidence_chunk_append (lo:=0) (m:=128) (n:=8) h128 incidence_chunk_128
  have h144 : incidenceChunk 0 144=true :=
    incidence_chunk_append (lo:=0) (m:=136) (n:=8) h136 incidence_chunk_136
  have h152 : incidenceChunk 0 152=true :=
    incidence_chunk_append (lo:=0) (m:=144) (n:=8) h144 incidence_chunk_144
  have h160 : incidenceChunk 0 160=true :=
    incidence_chunk_append (lo:=0) (m:=152) (n:=8) h152 incidence_chunk_152
  have h168 : incidenceChunk 0 168=true :=
    incidence_chunk_append (lo:=0) (m:=160) (n:=8) h160 incidence_chunk_160
  have h176 : incidenceChunk 0 176=true :=
    incidence_chunk_append (lo:=0) (m:=168) (n:=8) h168 incidence_chunk_168
  have h184 : incidenceChunk 0 184=true :=
    incidence_chunk_append (lo:=0) (m:=176) (n:=8) h176 incidence_chunk_176
  have h192 : incidenceChunk 0 192=true :=
    incidence_chunk_append (lo:=0) (m:=184) (n:=8) h184 incidence_chunk_184
  have h200 : incidenceChunk 0 200=true :=
    incidence_chunk_append (lo:=0) (m:=192) (n:=8) h192 incidence_chunk_192
  have h208 : incidenceChunk 0 208=true :=
    incidence_chunk_append (lo:=0) (m:=200) (n:=8) h200 incidence_chunk_200
  have h216 : incidenceChunk 0 216=true :=
    incidence_chunk_append (lo:=0) (m:=208) (n:=8) h208 incidence_chunk_208
  have h224 : incidenceChunk 0 224=true :=
    incidence_chunk_append (lo:=0) (m:=216) (n:=8) h216 incidence_chunk_216
  have h232 : incidenceChunk 0 232=true :=
    incidence_chunk_append (lo:=0) (m:=224) (n:=8) h224 incidence_chunk_224
  have h240 : incidenceChunk 0 240=true :=
    incidence_chunk_append (lo:=0) (m:=232) (n:=8) h232 incidence_chunk_232
  have h248 : incidenceChunk 0 248=true :=
    incidence_chunk_append (lo:=0) (m:=240) (n:=8) h240 incidence_chunk_240
  exact incidence_chunk_append (lo:=0) (m:=248) (n:=5) h248 incidence_chunk_248

theorem archive_opposite_I3_eq_receipt :
    archiveOppositeI3 (1:ZMod 1031) 559=G1Receipt.receiptI3 :=
  archive_opposite_I3_eq_receipt_of_grid incidence_full_grid

theorem archive_opposite_g1_coprime_1031 :
    IsCoprime (archiveOppositeS (1:ZMod 1031) 559)
      (archiveOppositeI3 (1:ZMod 1031) 559) := by
  rw [G1Tensor.archive_opposite_S_eq_receipt,archive_opposite_I3_eq_receipt]
  exact G1Receipt.receipt_coprime

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
