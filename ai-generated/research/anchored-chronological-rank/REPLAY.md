### Augmented cut: exact prefix balance

Checked the standalone module and its typed consumer with
`lean -M2048 -j1 -DwarningAsError=true`, in that order:

| Lean | Mathlib commit | Module | Typed audit |
|---|---|---|---|
| 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` | pass | pass |
| 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | pass | pass |

The audit instantiates the abstract readout and the entire initial-segment
formula on `Fin n` for every gap e ≤ a ≤ n. All four exported proofs
report only `propext`, `Classical.choice`, and `Quot.sound`.
This checks the cut identity, not the subsequent block packing or
Runge–Kutta stage counts. A separate 4.36.0 `leanchecker` replay stopped
at the 1.75 GiB memory cap; no separate 4.34.1 replay was attempted.

SHA-256 of the checked [module](../../lean/RKCert/ReviewedNative/Chronological/AugmentedCut.lean) and [typed audit](AuditAugmentedCut.lean):

```
651df4f4ec8fe2a6f212a65ce5c5d4d070d47c3866bf485f0e4dabaea8db371e  RKCert/ReviewedNative/Chronological/AugmentedCut.lean
7707aaf69bb7963fe308ebcb6d3bd13433fc7aacb36f340c3c03a19a83ffeaa3  AuditAugmentedCut.lean
```

### The two images and the last seed

Using the same compiler flags and pins, compiled
[Compression](../../lean/RKCert/ReviewedNative/Chronological/Compression.lean),
[Band](../../lean/RKCert/ReviewedNative/Chronological/Band.lean),
[BandRank](../../lean/RKCert/ReviewedNative/Chronological/BandRank.lean)
and the [joint audit](AuditAnchoredImages.lean) on both versions.
The audit checks both images, a vector of the common preimage with
first entry one, and every weak and strict augmented cut on that same
witness. Its eight axiom reports contain only the three axioms above.
The rank-packing and stage-count steps remain written arguments.

On both pins, the unchanged JetReduction, LargeBandRank, GradedSeparation
and GradedStep sources from `500e1c22f` recompiled against these modules.
All 43 commands of the previous strict signature/axiom audit produced
byte-identical output (SHA-256
`425ac9b30404dafd93a201b0c7787abf2575df87e63f58e2b5793a4ff3d39215`).

The compressor needs only the last monomial seed, not a new column or
an inverse of the width. Put \(v=E_d\), \(n=d+1\), and \(w=v-Mv\in U\).
To \(nTv-Cv\in V\) add \(Cw-nTw\in V\); normalization gives
\(nMTMv-CMv\in MV\) because \(MCM=CM\). The existing compressed row
action on \(v\) now gives \(nBh_d-Xh_d\in W\). The previous strict
and weak existence theorems project the same constructor, without
assuming this last seed.

SHA-256:

```
8e0643a477da84445ab7dc48716b33549e7d9a13760f3308e2468747b8800b81  RKCert/ReviewedNative/Chronological/Compression.lean
37fe807efe7f01a62493bf91caf06d6ef68644808ecd39d67f79a3ebc63b1084  RKCert/ReviewedNative/Chronological/Band.lean
e69943656ef2880f3dc568f0bc7d0a08937f74131ee1b7bc193b127d95d24253  RKCert/ReviewedNative/Chronological/BandRank.lean
fd63e0c05b5daf9fa673a859f99e04e78ff26439adf3944db7129946820792e8  AuditAnchoredImages.lean
```

Historical receipts for the previous compression and band sources remain
unchanged. For the exact old source bytes in those receipts, see the
[pre-consolidation revision](https://github.com/dzhang314/RKResearch/tree/500e1c22fe7010cb8dc32f3cc6358f84d1b6165b/ai-generated/lean/RKCert/ReviewedNative/Chronological).

### Anchor and the common residual space

The [rank theorem](../../lean/RKCert/ReviewedNative/Chronological/AnchoredWindow.lean)
now proves the width thresholds of the written estimate with leading
coefficient \(2/(3\sqrt5)\). It uses the shared clock projections and
both residual images, including the last seed. The
[causal wrapper](../../lean/RKCert/ReviewedNative/Chronological/AnchoredCausal.lean)
takes the original triangular compression data and calls
`causal_residualBand_exists` directly. No old public theorem or source
receipt changed.

The four new modules and both typed audits ([window](AuditAnchoredWindow.lean),
[causal compression](AuditAnchoredCausal.lean)) compiled serially under the
same Lean and Mathlib pins and warnings-as-errors settings listed above.
The [initial source revision](https://github.com/dzhang314/RKResearch/tree/e9cdda4c0f1e87fe60291b05011fd9635bf82d78/ai-generated/research/anchored-chronological-rank)
retains the earlier audit inputs.
Thirteen typed declarations and their axiom reports agreed across pins,
with only `propext`, `Classical.choice`, and `Quot.sound`. The causal audit
instantiates seven weak and strict cases, including widths 88, 120 and 112.
This checks the local rank jump on actual compression inputs, not the
two-ended RK stage count, the exceptional strict grade-six threshold
(which uses its separate certificate), or the repeated-clock refinement.


### Counting prefix rank

Both pins also check the strengthened local threshold used in the
[written coefficient-one-third bound](../DIRK-LINEAR-WORD-BOUND.md).
The entry point `telescope_causal_rank_jump` checks that width
`2*k*(k-e)+k+e` forces a rank increment of at least `k`, with
`e=0` for a lower triangular primitive and `e=1` for a strictly
lower triangular primitive. The separate seven-jet theorem remains
the route to strict grade six. No stage-count assembly is asserted.

The [window](AuditAnchoredWindow.lean) and [causal](AuditAnchoredCausal.lean)
audits check nineteen declaration types and axiom reports. All thirteen
previous results match the earlier reports byte-for-byte. Ten new typed
examples pass alongside the seven earlier compression examples. The
runs use `-M2048 -j1 -DwarningAsError=true` and only
`propext`, `Classical.choice` and `Quot.sound` in the reported closures.


### Two-sided Runge–Kutta stage bounds

The [assembler](../../lean/RKCert/ReviewedNative/Chronological/WordRankBudget.lean),
`HasACWordOrder.two_sided_stages`, proves the two-sided word formula
over every nontrivial commutative ring for \(p\ge4\), for both weak and
strict triangularity and both parities. It uses a [virtual origin](../../lean/RKCert/ReviewedNative/Chronological/VirtualOrigin.lean)
and the same [graded rank step](../../lean/RKCert/ReviewedNative/Chronological/WordRankStep.lean)
on the forward and reversed spaces. The proof shares the physical
middle-rank count, including the odd-order endpoint case, with the
[earlier word theorem](../../lean/RKCert/ReviewedNative/ACWordDIRKUniform.lean).

Lean 4.34.1 and 4.36.0, with the Mathlib pins and serial settings above,
checked the 48-module source closure. [Rank steps](AuditWordRankStep.lean)
and [stage bounds](AuditWordRankBudget.lean) check six rank-step and
42 stage-bound examples on each pin. In particular, order 256 gives
1,312 DIRK and 1,427 ERK stages on the word conditions alone. Twelve
public declaration and axiom reports agree across pins, including the
[four legacy declarations](AuditLegacyWord.lean). The only reported
axioms are propext, Classical.choice and Quot.sound.

The conditional repeated-clock estimate is not part of this certificate.
The extension to rooted ERK order is checked below. The older hash-pinned
uniform source is preserved at [its checked revision](https://github.com/dzhang314/RKResearch/blob/e54ca21fbeac9852f4384c301e837508189d08cc/ai-generated/lean/RKCert/ReviewedNative/ACWordDIRKUniform.lean);
older replay manifests have not been changed.


### Ordinary rooted ERK surplus

The [rooted bridge](RKPaidTwoSidedStageBound.lean) proves
`RKResearch.HasOrder.erk_two_sided_stages` for order at least ten
over any nontrivial commutative ring, with a strictly lower triangular
stage matrix. It uses the already checked paid grade-five surplus
without copying the archive, and the same two-sided rank count as
the word proof. In particular the [typed audit](AuditPaidTwoSidedStageBound.lean)
checks the **1,428-stage** lower bound at order 256.

The [build list](ROOTED-BUILD.tsv) gives the exact source hashes,
repository-relative paths, and dependency order for 74 proof modules
and four audits. The eleven research inputs are the originals listed in
the earlier one-gap build manifest; no archived checksum changed.
To replay, use the same pinned external dependencies and options as
above, compiling each listed source as the module in the first column.
For a sparse checkout, extract the listed tracked files from the Git
revision of this certificate rather than substituting local copies.

Both pins checked the 15 rooted table cases together with all 42 earlier
word and six rank-step cases. Sixteen declaration and axiom reports agree
across both pins; the twelve earlier reports also match their previous
versions. No separate checker run was made. This verifies the finite
stage bound, not the asymptotic expansion or the conditional repeated-clock
refinement.

### Conditional DIRK word budget at threshold eight

The [native stage count](../../lean/RKCert/ReviewedNative/Chronological/WordRankBudget.lean)
now reuses the same accumulator for both the old schedules and
the second DIRK threshold eight. The new theorem is conditional:
the caller must supply both rank gains of at least two at the
two ranks where the schedules differ. It does **not** prove the
shifted six-row obstruction, the ordinary rooted surplus, or
the extra characteristic-zero stage. Those are written results.

From the Lean package, with its matching Mathlib dependencies:

```sh
lake build RKCert.ReviewedNative.Chronological.WordRankBudget
lake env lean -j1 -DwarningAsError=true \
  RKCert/ReviewedNative/Chronological/WordRankCoefficient.lean
lake env lean -j1 -DwarningAsError=true \
  --root=../research/anchored-chronological-rank \
  ../research/anchored-chronological-rank/AuditWordRankBudget.lean
```

The revised module and expanded [typed audit](AuditWordRankBudget.lean),
plus the unchanged coefficient-bound consumer, passed direct Lean
compilation on 4.34.1 (Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`)
and 4.36.0 (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), using
warm dependency objects, one Lean worker, and warnings as errors.
The Lean 4.37 release candidate and full projects were not rebuilt.
The prior six public signature and axiom printouts are byte-identical
on both pins. The audit checks conditional word floors
21, 24, 26, 29, 31 at orders 16–20 and 1316 at order 256, as well
as the old unconditional bounds 1312 and 1427 at order 256.
The [pre-refactor revision](https://github.com/dzhang314/RKResearch/tree/3691026ce4663a88dd2dc30768557818d4a47057)
preserves the old source bytes for historical receipts.

SHA-256 of checked inputs:

```text
9b2968932bb45a4201940bd7aabf6deef28c33b246cf3d928f98f7a406b30cd9  WordRankBudget.lean
aecf62be8bb588de77942ff03058a264ad9817e58e57804bfb9a0fb010821c95  AuditWordRankBudget.lean
```

### Conditional cumulative DIRK count at grade seven

The [same module](../../lean/RKCert/ReviewedNative/Chronological/WordRankBudget.lean)
now has a second conditional consumer. For each side that reaches
grade seven, a supplied gain of three dimensions from grades five
through seven replaces the two ordinary unit gains on that interval.
The accumulator then resumes with the previous threshold-eight
steps as separate hypotheses. This counts no earlier rooted
grade-six surplus a second time.

On both earlier pinned toolchains, the revised module and expanded
[typed audit](AuditWordRankBudget.lean) and unchanged
`WordRankCoefficient` passed the same direct Lean checks with
warnings as errors and warm exact dependencies. The prior signatures
and axiom printouts are byte-identical, including the conditional
threshold-eight API. The new theorem uses only the usual three
axioms. No full build or 4.37 RC check was run.

The audit derives the conditional word floors 18, 21, 23, 26, 28,
31, 33 at orders 14–20 and 1318 at order 256. At order fourteen,
it instantiates the theorem with only the forward block gain and
no tail obligation. It does not prove either rank gain, the
new grade-six written theorem, or the separate order-fourteen
characteristic-zero word floor 19. The earlier conditional source
and typed audit are preserved at [the previous revision](https://github.com/dzhang314/RKResearch/tree/cd3af5a634d80e0a7415a882e27bf2dfef26cbfe).

SHA-256 of checked inputs:

```text
44f58340c7248a9db7053ffa630c74e7b6eed35ec382c25bf863d6a91ec7b583  WordRankBudget.lean
8d8b2f2f97301b38756a18d796e1482631f643210d6570adb9314d1597f3666b  AuditWordRankBudget.lean
```

### Common-source transport on two adjacent subspace steps

The generic [Band lemma](../../lean/RKCert/ReviewedNative/Chronological/Band.lean)
`exists_proportional_mod_of_line_steps` uses only finite-dimensional
linear algebra over a field. If two linear maps advance the same
filtration and each of the two adjacent quotient dimensions is at
most one, a nonzero clock exit makes the other map proportional to
it modulo the middle space. The [typed audit](AuditCommonSourceTransport.lean)
tests the separate lower-grade memberships and the normalized residual
equality, including the exact-clock alternative when there is no exit.
This is the transport hypothesis for the DIRK written proof; it is
not the six-row bank obstruction or a new stage bound.

The module, audit and unchanged BandRank consumer passed direct Lean
checks with warnings as errors on both preceding pins (4.34.1,
4.36.0), using warm exact dependencies. The new lemma reports only
`propext`, `Classical.choice` and `Quot.sound`. The historical
Band hashes above remain tied to their recorded revisions; the exact
pre-change source and its consumers are at
[repository revision aa0de9c92](https://github.com/dzhang314/RKResearch/tree/aa0de9c9225837f6b1722779c2266ebd42da43c4).
No full project or 4.37 RC check was run.

SHA-256 of checked inputs:

```text
b9b483985a154d9d0399308d3e7733314aa2ea20e8f16e9ada10dd61f35137d4  Band.lean
87afc2280847c4bab17bc0151e6fba19dbe57c3e94b438295f2fa3deb667aa19  AuditCommonSourceTransport.lean
```

### Exact first-deficient block and error detection

The [anchored row witness](../../lean/RKCert/ReviewedNative/Chronological/AnchoredWindow.lean)
now supplies the actual prefix kernel and clock-image intersection. The
[plateau rank lemma](../../lean/RKCert/ReviewedNative/Chronological/AnchoredPlateau.lean)
uses that witness to split the exact charge of a flat interval. The
[saturation calculation](../../lean/RKCert/ReviewedNative/Chronological/AnchoredSaturation.lean)
then locates the three intervals of the first-deficient allocation. Finally
[error detection](../../lean/RKCert/ReviewedNative/Chronological/AnchoredDetection.lean)
proves that the primitive detects the error space at the start of the final
block, whose physical endpoints are \(g^2+3g-1\) and \(g^2+5g-1\).

The named modules and [import audit](AuditAnchoredDetection.lean) check
against Lean 4.34.1 and 4.36.0. The five previous AnchoredWindow theorem
signatures and two AnchoredCausal signatures are unchanged on both pins.
These lemmas verify the interval and detection parts of the
[written rank argument](../DIRK-ALL-FIRST-DEFICIENT.md), not its rational
transfer or the resulting higher stage floors. Earlier receipts describe
their original source revisions.

### Rows and columns of the final full block

The [clock-fiber identity](../../lean/RKCert/ReviewedNative/Chronological/ClockPlateauFiber.lean)
and the [full-block row theorem](../../lean/RKCert/ReviewedNative/Chronological/AnchoredFullBlock.lean)
give kernel equal to image, of dimension (g), for the restricted primitive,
which also commutes with its clock. The [column bridge](../../lean/RKCert/ReviewedNative/Chronological/AnchoredBlockColumns.lean)
gives the corresponding column equalities for the literal block as well
as an abstract lemma with arbitrary finite row and column index set.
The three modules and a fresh [named import audit](AuditAnchoredBlockColumns.lean)
passed on Lean 4.34.1 and 4.36.0 with matching output; the five audited
theorems use only the standard axioms. The lifted prefix kernel and
rational transfer are not covered, so no new unconditional stage count
is certified here.

### The physical prefix kernel

The [prefix theorem](../../lean/RKCert/ReviewedNative/Chronological/AnchoredPrefixKernel.lean)
identifies the primitive kernel after quotienting by errors with the
zero-extension of the literal block kernel. The
[clock–primitive entrance](../../lean/RKCert/ReviewedNative/Chronological/AnchoredPrefixPencil.lean)
proves surjectivity to the error quotient and identifies the joint
clock and primitive kernel as the zero-extended zero-clock block part.
These use the physical prefix and do not assume isolation of the
compressed virtual stage or any additional diagonal regularity.

Both versions and the [named audit](AuditAnchoredPrefixPencil.lean)
passed on Lean 4.34.1 and 4.36.0, with identical reported axioms and theorem
type. This supplies the entrance to the written shifted-chain argument;
it does not yet verify that argument or change the certified stage count.

### Clock endpoints and the zero-clock part

The [endpoint lemma](../../lean/RKCert/ReviewedNative/Chronological/AnchoredPencilEndpoint.lean)
shows that the physical clock map surjects onto the local error quotient
at every cut, given the actual zero anchor and the nonzero divided-power
scalars. In the first-deficient allocation the joint clock/primitive
kernel has dimension at most half the block rank.
Both pins checked the source and [named audit](AuditAnchoredPencilEndpoint.lean).
This verifies an input to the shifted-chain cofactor count, not that count.

### A mixed-row sample budget for polynomial minors

The [sampled minor lemma](../../lean/RKCert/ReviewedNative/Chronological/SampledMinor.lean)
handles a rectangular polynomial matrix with affine selected rows and
constant remaining rows. For each square subminor, a finite sample pays
the whole matrix kernel dimension minus the number of omitted columns,
or zero if that difference is negative. The leading matrix at infinity
pays the same way, taking constant row coefficients unchanged. For a
nonzero determinant, these charges together cannot exceed the number
of selected affine rows. The product of the finite factors also divides
the determinant, with no nonzero requirement.

Both versions compiled this Mathlib-only source and the
[named import audit](AuditSampledMinor.lean). This is the degree and
divisibility engine for the proposed shifted-chain proof; the actual
shifted-chain existence argument is not part of this certificate.

### Actual RK columns at the finite samples

The [guarded shifted pencil](../../lean/RKCert/ReviewedNative/Chronological/ShiftedChainPencil.lean)
retains its constant shift equations, and its selected minors satisfy the
mixed-row budget. The [ordinary-power normalization](../../lean/RKCert/ReviewedNative/Chronological/OrdinaryPowerBank.lean)
supplies the actual RK sample columns. In the first-deficient case
[every paid start has a nonzero kernel vector](../../lean/RKCert/ReviewedNative/Chronological/AnchoredChainSamples.lean).
The [aggregated budget](../../lean/RKCert/ReviewedNative/Chronological/AnchoredSampleBudget.lean)
counts all \(d-t\) distinct nonzero starts against a nonzero full-column
minor; the zero and infinity nullities are explicit in that inequality.

All named source builds and both [sample](AuditActualChain.lean) and
[budget](AuditAnchoredSampleBudget.lean) import audits passed on
Lean 4.34.1 and 4.36.0 with identical reported theorem types and standard
axioms. Full-column minor selection, exact endpoint rank losses,
and the rational transfer remain to be formalized.

### A nonzero rational chain

The [concrete endpoint calculation](../../lean/RKCert/ReviewedNative/Chronological/AnchoredChainEndpoints.lean)
charges both zero and infinity by at least the paid shift length,
keeping the constant equations unchanged at infinity.
The [minor exit](../../lean/RKCert/ReviewedNative/Chronological/AnchoredFullMinorExit.lean)
then makes every full-column minor retaining those constant rows
vanish. The [row selector](../../lean/RKCert/ReviewedNative/Chronological/RationalMinorSelection.lean)
shows that such a nonzero minor would have been available at full rank.
Together these give a [nonzero rational chain kernel](../../lean/RKCert/ReviewedNative/Chronological/AnchoredRationalChain.lean)
for the first-deficient bank, with an onto head guard complementary
to the joint clock/primitive kernel and physical quotient coordinates.

Both Lean 4.34.1 and 4.36.0 emitted the five named modules and passed the
[rational-chain audit](AuditRationalChain.lean). The prior shifted-pencil
theorem signatures are unchanged. The result is existence of a rational
chain, not an invertible rational transfer, and does not yet raise the
Lean-certified stage floor.

### Translation and stabilization of rational start spaces

The [rational parameter shift](../../lean/RKCert/ReviewedNative/Chronological/RationalParameterShift.lean)
extends polynomial translation to the rational function field.
The [shifted start flag](../../lean/RKCert/ReviewedNative/Chronological/ShiftedStartFlag.lean)
proves that before the chain length a nested start space stabilizes
if that length covers the codimension of the dead subspace and a
chain has its head outside that subspace.
The [translated pencil client](../../lean/RKCert/ReviewedNative/Chronological/TranslatedChainStarts.lean)
untwists rational states and identifies the translated kernels.

All three modules and the [named import audit](AuditShiftedStartFlag.lean)
passed on Lean 4.34.1 and 4.36.0 with identical theorem types and standard
axioms. This is the abstract stabilization step, not yet the full concrete
RK transfer: the concrete head and prefix rank estimates and the
no-predecessor proof are still separate.
