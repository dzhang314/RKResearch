# The actual clean first opening earns the primitive clock guard

The two arithmetic norm exclusions now have a direct original-tableau
application, independent of the large general vertical-end dispatcher.

Let K be a characteristic-zero field. Suppose F is an actual full
nine-edge frame of an order-eight, lower-triangular RK tableau with
common nonzero diagonal g. If U = F.t/g obeys 1+2U-U^2=0, then
the opposite ratio V = F.u/g differs from 1 and 2. Indeed, the actual
fourth-clock eliminants for a chronological frame give the strict-mass
and strict-clock pair in either vertical rear case. Their ordinary
front opening is U, so it differs from 0, 1 and 2 by the quadratic
equation. The existing rear-entry and pair certificates pay the two
original sextic form zeros. The separately audited quadratic norms
exclude them. Frame chronology identifies the openings without
assigning arbitrary weights or clocks.

The two actual end factors F.t and F.u are nonzero. Thus all six
ratio factors and the nonzero diagonal pay the genuine primitive
clock guard

    g^4 U^3 (U-1)^2 (U-2) V^3 (V-1)^2 (V-2) != 0.

The endpoint is
**RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.actual_clean_ratio_guard_ne**.
It does not assume the source-only quadratic defect, the opposite beta
condition, a nonzero cofactor, or either archive equation S or I3.
This is not a valuation or complete stage-count lower-bound theorem.

The pure row/guard definitions and original gate lemmas are moved
verbatim into SDIRK8NineOriginalRegularClockCore. To retain the
old public API without duplicate declarations, COMPATIBILITY.diff
shows the exact split of SDIRK8NineOriginalRegularClockGate into a
wrapper importing this core and retaining its old heavy import and
the unchanged general ratioGuard_ne theorem. The new core and
physical theorem are freshly kernel-checked. The historical heavy
wrapper closure is not freshly rebuilt in this packet; that ancestor
build encountered the recorded resource cap. Historical receipts are
replayed from their pinned Git revisions, never silently repinned.

The proof reuses only nine unchanged public rear/pair files beyond the
audited norm parent, as well as the two new proof sources and four-print
audit. The historical dependency graph is re-derived from the immutable
Git parent 2485ab5ea9f55e5a7365755b821ea9a8987ed56d. No historical source
or 7,685-entry ancestor table is copied. The two earlier explicitly
reviewed historical diagnostic-bearing ancestor objects retain their
old byte pins. All twelve newly checked source outputs are clean and
the audit contains only the three standard axioms. The largest new
peak RSS was 1,896,160 KiB.

Replay using the pinned stock Lean and a verified historical ancestor
overlay plus the exact norm parent output overlay:

    python3 -B replay.py --repo REPO --lean LEAN --library-root REPO/.lake/packages --norm-seal NORM_PACKET --ancestor LEGACY_OVERLAY --ancestor NORM_OUTPUT --verify-only

For an independent fresh check replace --verify-only by --output NEW_DIRECTORY.
The 1,537 historical source hashes are checked via the pinned Git graph
and aggregate; the initial 7,705 object files are verified byte-for-byte
via their exact aggregate, including 20 selected norm-parent files.
The replay references the parent ARTIFACTS hash and accepted source
hashes, so canonical moves of the parent proof files do not duplicate
them. The 50 stock families, exact 60 new artifact hashes and exact
four-declaration standard-only audit are checked under serial
30-second/3-GiB per-module caps using the historical pinned engine.
