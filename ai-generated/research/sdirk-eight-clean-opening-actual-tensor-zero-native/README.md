# Actual clean-opening symmetric clock zero

Let (F) be an original nine-edge frame of an ordinary order-eight
lower-triangular Runge–Kutta tableau over a characteristic-zero field,
with common nonzero diagonal (g). Write (U=F.t/g), (V=F.u/g).
Assume the first opening is clean, meaning `beta (F.t/g)=0).

This packet proves the actual necessary equation

    tensorValue g (U+V) (U*V) SymmetricSource.coefficients = 0.

The endpoint is
**RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.actual_clean_archive_tensor_zero**.

It does not require the source-only ordinary defect hypothesis or a
nonzero opposite beta. It does not establish a common incidence zero,
valuation membership, diagonal integrality, or the unrestricted
strict-SDIRK stage bound.

## Proof

The independently checked original integral-clock-zero packet supplies
`integralCofactor g U V=0` without a ratio-guard assumption.
The independently checked clean physical guard packet supplies
`ratioGuard g U V≠0` on this chart.

The two sides of the original division-free clock identity have first
ratio degree at most 36. All 37 integer first-ratio specializations
0 through 36 are checked by the existing historical kernel arithmetic
certificates; the diagonal and the opposite ratio remain arbitrary in
each specialization. The original interpolation theorem therefore
gives, over every characteristic-zero field,

    integralCofactor g U V =
      10070523904 * (ratioGuard g U V)^3
        * tensorValue g (U+V) (U*V) SymmetricSource.coefficients.

The exact kernel arithmetic checks include the signed-coefficient
magnitude bound and the degree-separation checks, not merely agreement
at a numerical diagonal or opposite opening. The physical theorem
cancels only the nonzero displayed multiplier, already earned from
the clean chart. It divides by no individual cofactor.

The isolated ClockKroneckerOriginal source changes just its old
RegularIntegralClockCofactor import to the checked pure IntegralCore.
The other 43 historical proof sources are unchanged Git blobs. The
new physical endpoint and its focused audit are small. No old wrapper
or historical source lock is changed by this standalone packet; use
the isolated replay instead of importing both alternate closures
into the same build.

## Checked scope and replay

All 45 proof files and the focused audit were compiled serially with
stock Lean 4.36.0, default heartbeat limits, hard 30-second/3-GiB
per-file caps, and zero new diagnostics. The 45 proof files took
336.507 seconds in aggregate; the largest peak RSS was 2,116,020 KiB.
The separate audit took 1.164 seconds. It printed three names depending
only on propext and Quot.sound, one name with no axioms, and six names
depending only on propext, Classical.choice, and Quot.sound. The audit
bytes and exact ten names are pinned; AUDIT-EXPECTATIONS records nine
nonempty axiom-dependency lines for the existing replay engine.

The replay derives its historical source graph from immutable parent
2485ab5ea9f55e5a7365755b821ea9a8987ed56d. It verifies the 1,582
historical ancestor sources, seven parent-local source modules, 43
unchanged historical sources to rebuild, and all 46 build source
pins (including the audit). It verifies all 7,945 ancestor artifacts
using the three previously sealed public parent packets and the
legacy object aggregate, and all 54 stock module families. The
230 new artifact hashes and total 8,175-file result are pinned. No
earlier source files, coefficient tables, or ancestor lock tables
are recopied.

    python3 -B replay.py --repo REPO --lean LEAN --library-root REPO/.lake/packages \
      --ancestor LEGACY_OVERLAY --ancestor LITERAL_ROW_OVERLAY \
      --ancestor NORM_OUTPUT --ancestor PHYSICAL_OUTPUT --ancestor ZERO_OUTPUT \
      --verify-only

Multiple verified ancestor overlays may be supplied; every overlapping
candidate must agree byte for byte. The three parent packets default to
their public research paths in REPO; explicit --norm-seal,
--physical-seal and --zero-seal arguments are available if they are
elsewhere. A combined verified ingress overlay is also acceptable.

For a fresh independent check use --output NEW_DIRECTORY instead of
--verify-only. The replay uses the pinned historical serial build engine,
checks every newly produced artifact, and compares the exact audit.
