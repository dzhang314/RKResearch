module


public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHPilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk008
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk040
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk072
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk104
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk136
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk168
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk200
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk232
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk264
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk296
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk328
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk360
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk392
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk424
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk456
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk488
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk520
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHChunk552

@[expose] public section

/-! The checked exact capsules cover all 578 diagonal residues.
Join only their bounded range proofs. The fixed-section H polynomial
identity follows from the already proved degree bounds and injective
grid theorem. No residue-extension transfer or valuation conclusion
is made here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial

private theorem h_block_000 : hChunk 0 8=true := by
  exact h_chunk_append (lo:=0) (m:=4) (n:=4) h_chunk_000 h_chunk_004

private theorem h_block_008 : hChunk 8 32=true := by
  have h1 : hChunk 8 8=true :=
    h_chunk_append (lo:=8) (m:=4) (n:=4) h_chunk_008 h_chunk_012
  have h2 : hChunk 8 12=true :=
    h_chunk_append (lo:=8) (m:=8) (n:=4) h1 h_chunk_016
  have h3 : hChunk 8 16=true :=
    h_chunk_append (lo:=8) (m:=12) (n:=4) h2 h_chunk_020
  have h4 : hChunk 8 20=true :=
    h_chunk_append (lo:=8) (m:=16) (n:=4) h3 h_chunk_024
  have h5 : hChunk 8 24=true :=
    h_chunk_append (lo:=8) (m:=20) (n:=4) h4 h_chunk_028
  have h6 : hChunk 8 28=true :=
    h_chunk_append (lo:=8) (m:=24) (n:=4) h5 h_chunk_032
  exact h_chunk_append (lo:=8) (m:=28) (n:=4) h6 h_chunk_036

private theorem h_block_040 : hChunk 40 32=true := by
  have h1 : hChunk 40 8=true :=
    h_chunk_append (lo:=40) (m:=4) (n:=4) h_chunk_040 h_chunk_044
  have h2 : hChunk 40 12=true :=
    h_chunk_append (lo:=40) (m:=8) (n:=4) h1 h_chunk_048
  have h3 : hChunk 40 16=true :=
    h_chunk_append (lo:=40) (m:=12) (n:=4) h2 h_chunk_052
  have h4 : hChunk 40 20=true :=
    h_chunk_append (lo:=40) (m:=16) (n:=4) h3 h_chunk_056
  have h5 : hChunk 40 24=true :=
    h_chunk_append (lo:=40) (m:=20) (n:=4) h4 h_chunk_060
  have h6 : hChunk 40 28=true :=
    h_chunk_append (lo:=40) (m:=24) (n:=4) h5 h_chunk_064
  exact h_chunk_append (lo:=40) (m:=28) (n:=4) h6 h_chunk_068

private theorem h_block_072 : hChunk 72 32=true := by
  have h1 : hChunk 72 8=true :=
    h_chunk_append (lo:=72) (m:=4) (n:=4) h_chunk_072 h_chunk_076
  have h2 : hChunk 72 12=true :=
    h_chunk_append (lo:=72) (m:=8) (n:=4) h1 h_chunk_080
  have h3 : hChunk 72 16=true :=
    h_chunk_append (lo:=72) (m:=12) (n:=4) h2 h_chunk_084
  have h4 : hChunk 72 20=true :=
    h_chunk_append (lo:=72) (m:=16) (n:=4) h3 h_chunk_088
  have h5 : hChunk 72 24=true :=
    h_chunk_append (lo:=72) (m:=20) (n:=4) h4 h_chunk_092
  have h6 : hChunk 72 28=true :=
    h_chunk_append (lo:=72) (m:=24) (n:=4) h5 h_chunk_096
  exact h_chunk_append (lo:=72) (m:=28) (n:=4) h6 h_chunk_100

private theorem h_block_104 : hChunk 104 32=true := by
  have h1 : hChunk 104 8=true :=
    h_chunk_append (lo:=104) (m:=4) (n:=4) h_chunk_104 h_chunk_108
  have h2 : hChunk 104 12=true :=
    h_chunk_append (lo:=104) (m:=8) (n:=4) h1 h_chunk_112
  have h3 : hChunk 104 16=true :=
    h_chunk_append (lo:=104) (m:=12) (n:=4) h2 h_chunk_116
  have h4 : hChunk 104 20=true :=
    h_chunk_append (lo:=104) (m:=16) (n:=4) h3 h_chunk_120
  have h5 : hChunk 104 24=true :=
    h_chunk_append (lo:=104) (m:=20) (n:=4) h4 h_chunk_124
  have h6 : hChunk 104 28=true :=
    h_chunk_append (lo:=104) (m:=24) (n:=4) h5 h_chunk_128
  exact h_chunk_append (lo:=104) (m:=28) (n:=4) h6 h_chunk_132

private theorem h_block_136 : hChunk 136 32=true := by
  have h1 : hChunk 136 8=true :=
    h_chunk_append (lo:=136) (m:=4) (n:=4) h_chunk_136 h_chunk_140
  have h2 : hChunk 136 12=true :=
    h_chunk_append (lo:=136) (m:=8) (n:=4) h1 h_chunk_144
  have h3 : hChunk 136 16=true :=
    h_chunk_append (lo:=136) (m:=12) (n:=4) h2 h_chunk_148
  have h4 : hChunk 136 20=true :=
    h_chunk_append (lo:=136) (m:=16) (n:=4) h3 h_chunk_152
  have h5 : hChunk 136 24=true :=
    h_chunk_append (lo:=136) (m:=20) (n:=4) h4 h_chunk_156
  have h6 : hChunk 136 28=true :=
    h_chunk_append (lo:=136) (m:=24) (n:=4) h5 h_chunk_160
  exact h_chunk_append (lo:=136) (m:=28) (n:=4) h6 h_chunk_164

private theorem h_block_168 : hChunk 168 32=true := by
  have h1 : hChunk 168 8=true :=
    h_chunk_append (lo:=168) (m:=4) (n:=4) h_chunk_168 h_chunk_172
  have h2 : hChunk 168 12=true :=
    h_chunk_append (lo:=168) (m:=8) (n:=4) h1 h_chunk_176
  have h3 : hChunk 168 16=true :=
    h_chunk_append (lo:=168) (m:=12) (n:=4) h2 h_chunk_180
  have h4 : hChunk 168 20=true :=
    h_chunk_append (lo:=168) (m:=16) (n:=4) h3 h_chunk_184
  have h5 : hChunk 168 24=true :=
    h_chunk_append (lo:=168) (m:=20) (n:=4) h4 h_chunk_188
  have h6 : hChunk 168 28=true :=
    h_chunk_append (lo:=168) (m:=24) (n:=4) h5 h_chunk_192
  exact h_chunk_append (lo:=168) (m:=28) (n:=4) h6 h_chunk_196

private theorem h_block_200 : hChunk 200 32=true := by
  have h1 : hChunk 200 8=true :=
    h_chunk_append (lo:=200) (m:=4) (n:=4) h_chunk_200 h_chunk_204
  have h2 : hChunk 200 12=true :=
    h_chunk_append (lo:=200) (m:=8) (n:=4) h1 h_chunk_208
  have h3 : hChunk 200 16=true :=
    h_chunk_append (lo:=200) (m:=12) (n:=4) h2 h_chunk_212
  have h4 : hChunk 200 20=true :=
    h_chunk_append (lo:=200) (m:=16) (n:=4) h3 h_chunk_216
  have h5 : hChunk 200 24=true :=
    h_chunk_append (lo:=200) (m:=20) (n:=4) h4 h_chunk_220
  have h6 : hChunk 200 28=true :=
    h_chunk_append (lo:=200) (m:=24) (n:=4) h5 h_chunk_224
  exact h_chunk_append (lo:=200) (m:=28) (n:=4) h6 h_chunk_228

private theorem h_block_232 : hChunk 232 32=true := by
  have h1 : hChunk 232 8=true :=
    h_chunk_append (lo:=232) (m:=4) (n:=4) h_chunk_232 h_chunk_236
  have h2 : hChunk 232 12=true :=
    h_chunk_append (lo:=232) (m:=8) (n:=4) h1 h_chunk_240
  have h3 : hChunk 232 16=true :=
    h_chunk_append (lo:=232) (m:=12) (n:=4) h2 h_chunk_244
  have h4 : hChunk 232 20=true :=
    h_chunk_append (lo:=232) (m:=16) (n:=4) h3 h_chunk_248
  have h5 : hChunk 232 24=true :=
    h_chunk_append (lo:=232) (m:=20) (n:=4) h4 h_chunk_252
  have h6 : hChunk 232 28=true :=
    h_chunk_append (lo:=232) (m:=24) (n:=4) h5 h_chunk_256
  exact h_chunk_append (lo:=232) (m:=28) (n:=4) h6 h_chunk_260

private theorem h_block_264 : hChunk 264 32=true := by
  have h1 : hChunk 264 8=true :=
    h_chunk_append (lo:=264) (m:=4) (n:=4) h_chunk_264 h_chunk_268
  have h2 : hChunk 264 12=true :=
    h_chunk_append (lo:=264) (m:=8) (n:=4) h1 h_chunk_272
  have h3 : hChunk 264 16=true :=
    h_chunk_append (lo:=264) (m:=12) (n:=4) h2 h_chunk_276
  have h4 : hChunk 264 20=true :=
    h_chunk_append (lo:=264) (m:=16) (n:=4) h3 h_chunk_280
  have h5 : hChunk 264 24=true :=
    h_chunk_append (lo:=264) (m:=20) (n:=4) h4 h_chunk_284
  have h6 : hChunk 264 28=true :=
    h_chunk_append (lo:=264) (m:=24) (n:=4) h5 h_chunk_288
  exact h_chunk_append (lo:=264) (m:=28) (n:=4) h6 h_chunk_292

private theorem h_block_296 : hChunk 296 32=true := by
  have h1 : hChunk 296 8=true :=
    h_chunk_append (lo:=296) (m:=4) (n:=4) h_chunk_296 h_chunk_300
  have h2 : hChunk 296 12=true :=
    h_chunk_append (lo:=296) (m:=8) (n:=4) h1 h_chunk_304
  have h3 : hChunk 296 16=true :=
    h_chunk_append (lo:=296) (m:=12) (n:=4) h2 h_chunk_308
  have h4 : hChunk 296 20=true :=
    h_chunk_append (lo:=296) (m:=16) (n:=4) h3 h_chunk_312
  have h5 : hChunk 296 24=true :=
    h_chunk_append (lo:=296) (m:=20) (n:=4) h4 h_chunk_316
  have h6 : hChunk 296 28=true :=
    h_chunk_append (lo:=296) (m:=24) (n:=4) h5 h_chunk_320
  exact h_chunk_append (lo:=296) (m:=28) (n:=4) h6 h_chunk_324

private theorem h_block_328 : hChunk 328 32=true := by
  have h1 : hChunk 328 8=true :=
    h_chunk_append (lo:=328) (m:=4) (n:=4) h_chunk_328 h_chunk_332
  have h2 : hChunk 328 12=true :=
    h_chunk_append (lo:=328) (m:=8) (n:=4) h1 h_chunk_336
  have h3 : hChunk 328 16=true :=
    h_chunk_append (lo:=328) (m:=12) (n:=4) h2 h_chunk_340
  have h4 : hChunk 328 20=true :=
    h_chunk_append (lo:=328) (m:=16) (n:=4) h3 h_chunk_344
  have h5 : hChunk 328 24=true :=
    h_chunk_append (lo:=328) (m:=20) (n:=4) h4 h_chunk_348
  have h6 : hChunk 328 28=true :=
    h_chunk_append (lo:=328) (m:=24) (n:=4) h5 h_chunk_352
  exact h_chunk_append (lo:=328) (m:=28) (n:=4) h6 h_chunk_356

private theorem h_block_360 : hChunk 360 32=true := by
  have h1 : hChunk 360 8=true :=
    h_chunk_append (lo:=360) (m:=4) (n:=4) h_chunk_360 h_chunk_364
  have h2 : hChunk 360 12=true :=
    h_chunk_append (lo:=360) (m:=8) (n:=4) h1 h_chunk_368
  have h3 : hChunk 360 16=true :=
    h_chunk_append (lo:=360) (m:=12) (n:=4) h2 h_chunk_372
  have h4 : hChunk 360 20=true :=
    h_chunk_append (lo:=360) (m:=16) (n:=4) h3 h_chunk_376
  have h5 : hChunk 360 24=true :=
    h_chunk_append (lo:=360) (m:=20) (n:=4) h4 h_chunk_380
  have h6 : hChunk 360 28=true :=
    h_chunk_append (lo:=360) (m:=24) (n:=4) h5 h_chunk_384
  exact h_chunk_append (lo:=360) (m:=28) (n:=4) h6 h_chunk_388

private theorem h_block_392 : hChunk 392 32=true := by
  have h1 : hChunk 392 8=true :=
    h_chunk_append (lo:=392) (m:=4) (n:=4) h_chunk_392 h_chunk_396
  have h2 : hChunk 392 12=true :=
    h_chunk_append (lo:=392) (m:=8) (n:=4) h1 h_chunk_400
  have h3 : hChunk 392 16=true :=
    h_chunk_append (lo:=392) (m:=12) (n:=4) h2 h_chunk_404
  have h4 : hChunk 392 20=true :=
    h_chunk_append (lo:=392) (m:=16) (n:=4) h3 h_chunk_408
  have h5 : hChunk 392 24=true :=
    h_chunk_append (lo:=392) (m:=20) (n:=4) h4 h_chunk_412
  have h6 : hChunk 392 28=true :=
    h_chunk_append (lo:=392) (m:=24) (n:=4) h5 h_chunk_416
  exact h_chunk_append (lo:=392) (m:=28) (n:=4) h6 h_chunk_420

private theorem h_block_424 : hChunk 424 32=true := by
  have h1 : hChunk 424 8=true :=
    h_chunk_append (lo:=424) (m:=4) (n:=4) h_chunk_424 h_chunk_428
  have h2 : hChunk 424 12=true :=
    h_chunk_append (lo:=424) (m:=8) (n:=4) h1 h_chunk_432
  have h3 : hChunk 424 16=true :=
    h_chunk_append (lo:=424) (m:=12) (n:=4) h2 h_chunk_436
  have h4 : hChunk 424 20=true :=
    h_chunk_append (lo:=424) (m:=16) (n:=4) h3 h_chunk_440
  have h5 : hChunk 424 24=true :=
    h_chunk_append (lo:=424) (m:=20) (n:=4) h4 h_chunk_444
  have h6 : hChunk 424 28=true :=
    h_chunk_append (lo:=424) (m:=24) (n:=4) h5 h_chunk_448
  exact h_chunk_append (lo:=424) (m:=28) (n:=4) h6 h_chunk_452

private theorem h_block_456 : hChunk 456 32=true := by
  have h1 : hChunk 456 8=true :=
    h_chunk_append (lo:=456) (m:=4) (n:=4) h_chunk_456 h_chunk_460
  have h2 : hChunk 456 12=true :=
    h_chunk_append (lo:=456) (m:=8) (n:=4) h1 h_chunk_464
  have h3 : hChunk 456 16=true :=
    h_chunk_append (lo:=456) (m:=12) (n:=4) h2 h_chunk_468
  have h4 : hChunk 456 20=true :=
    h_chunk_append (lo:=456) (m:=16) (n:=4) h3 h_chunk_472
  have h5 : hChunk 456 24=true :=
    h_chunk_append (lo:=456) (m:=20) (n:=4) h4 h_chunk_476
  have h6 : hChunk 456 28=true :=
    h_chunk_append (lo:=456) (m:=24) (n:=4) h5 h_chunk_480
  exact h_chunk_append (lo:=456) (m:=28) (n:=4) h6 h_chunk_484

private theorem h_block_488 : hChunk 488 32=true := by
  have h1 : hChunk 488 8=true :=
    h_chunk_append (lo:=488) (m:=4) (n:=4) h_chunk_488 h_chunk_492
  have h2 : hChunk 488 12=true :=
    h_chunk_append (lo:=488) (m:=8) (n:=4) h1 h_chunk_496
  have h3 : hChunk 488 16=true :=
    h_chunk_append (lo:=488) (m:=12) (n:=4) h2 h_chunk_500
  have h4 : hChunk 488 20=true :=
    h_chunk_append (lo:=488) (m:=16) (n:=4) h3 h_chunk_504
  have h5 : hChunk 488 24=true :=
    h_chunk_append (lo:=488) (m:=20) (n:=4) h4 h_chunk_508
  have h6 : hChunk 488 28=true :=
    h_chunk_append (lo:=488) (m:=24) (n:=4) h5 h_chunk_512
  exact h_chunk_append (lo:=488) (m:=28) (n:=4) h6 h_chunk_516

private theorem h_block_520 : hChunk 520 32=true := by
  have h1 : hChunk 520 8=true :=
    h_chunk_append (lo:=520) (m:=4) (n:=4) h_chunk_520 h_chunk_524
  have h2 : hChunk 520 12=true :=
    h_chunk_append (lo:=520) (m:=8) (n:=4) h1 h_chunk_528
  have h3 : hChunk 520 16=true :=
    h_chunk_append (lo:=520) (m:=12) (n:=4) h2 h_chunk_532
  have h4 : hChunk 520 20=true :=
    h_chunk_append (lo:=520) (m:=16) (n:=4) h3 h_chunk_536
  have h5 : hChunk 520 24=true :=
    h_chunk_append (lo:=520) (m:=20) (n:=4) h4 h_chunk_540
  have h6 : hChunk 520 28=true :=
    h_chunk_append (lo:=520) (m:=24) (n:=4) h5 h_chunk_544
  exact h_chunk_append (lo:=520) (m:=28) (n:=4) h6 h_chunk_548

private theorem h_block_552 : hChunk 552 26=true := by
  have h1 : hChunk 552 8=true :=
    h_chunk_append (lo:=552) (m:=4) (n:=4) h_chunk_552 h_chunk_556
  have h2 : hChunk 552 12=true :=
    h_chunk_append (lo:=552) (m:=8) (n:=4) h1 h_chunk_560
  have h3 : hChunk 552 16=true :=
    h_chunk_append (lo:=552) (m:=12) (n:=4) h2 h_chunk_564
  have h4 : hChunk 552 20=true :=
    h_chunk_append (lo:=552) (m:=16) (n:=4) h3 h_chunk_568
  have h5 : hChunk 552 24=true :=
    h_chunk_append (lo:=552) (m:=20) (n:=4) h4 h_chunk_572
  exact h_chunk_append (lo:=552) (m:=24) (n:=2) h5 h_chunk_576

theorem h_full_grid : hChunk 0 578=true := by
  have h040 : hChunk 0 40=true :=
    h_chunk_append (lo:=0) (m:=8) (n:=32) h_block_000 h_block_008
  have h072 : hChunk 0 72=true :=
    h_chunk_append (lo:=0) (m:=40) (n:=32) h040 h_block_040
  have h104 : hChunk 0 104=true :=
    h_chunk_append (lo:=0) (m:=72) (n:=32) h072 h_block_072
  have h136 : hChunk 0 136=true :=
    h_chunk_append (lo:=0) (m:=104) (n:=32) h104 h_block_104
  have h168 : hChunk 0 168=true :=
    h_chunk_append (lo:=0) (m:=136) (n:=32) h136 h_block_136
  have h200 : hChunk 0 200=true :=
    h_chunk_append (lo:=0) (m:=168) (n:=32) h168 h_block_168
  have h232 : hChunk 0 232=true :=
    h_chunk_append (lo:=0) (m:=200) (n:=32) h200 h_block_200
  have h264 : hChunk 0 264=true :=
    h_chunk_append (lo:=0) (m:=232) (n:=32) h232 h_block_232
  have h296 : hChunk 0 296=true :=
    h_chunk_append (lo:=0) (m:=264) (n:=32) h264 h_block_264
  have h328 : hChunk 0 328=true :=
    h_chunk_append (lo:=0) (m:=296) (n:=32) h296 h_block_296
  have h360 : hChunk 0 360=true :=
    h_chunk_append (lo:=0) (m:=328) (n:=32) h328 h_block_328
  have h392 : hChunk 0 392=true :=
    h_chunk_append (lo:=0) (m:=360) (n:=32) h360 h_block_360
  have h424 : hChunk 0 424=true :=
    h_chunk_append (lo:=0) (m:=392) (n:=32) h392 h_block_392
  have h456 : hChunk 0 456=true :=
    h_chunk_append (lo:=0) (m:=424) (n:=32) h424 h_block_424
  have h488 : hChunk 0 488=true :=
    h_chunk_append (lo:=0) (m:=456) (n:=32) h456 h_block_456
  have h520 : hChunk 0 520=true :=
    h_chunk_append (lo:=0) (m:=488) (n:=32) h488 h_block_488
  have h552 : hChunk 0 552=true :=
    h_chunk_append (lo:=0) (m:=520) (n:=32) h520 h_block_520
  exact h_chunk_append (lo:=0) (m:=552) (n:=26) h552 h_block_552

/-- Actual fixed U=559 diagonal-leading omitted-row polynomial,
not merely a coprime pair of independently supplied receipts. -/
theorem leading_h_eq_receipt :
    leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))=receiptHPoly :=
  leading_h_eq_receipt_of_grid h_full_grid

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
