# Complete five-share exclusion for the literal two-print 12+8 fold

There is no real ordinary order-14 tableau in the following
specific twenty-physical-stage architecture. Keep the first
nine literal old half-trapezoid rows up to one nonzero
scale, append three actual causal \(P_5,F_6\)-clean old
rows, and use the live original \(P_7+F_6\) decoder and
the literal sixth/seventh-print new fold. Only the five
distinct measured old rows carry old weights. The eight
new rows in reverse order start at their **sole physical
origin \(X=0\)**. The seven proper new numerical labels
are distinct: all five measured old labels occur as proper
new shares and the other two are distinct proper off
labels. The individual old and new weights are arbitrary
real numbers, with no sign or nonzero assumptions.

This closes all weights, old orders and reverse timings
in that specific five-proper-shared case. It is not a
stage-count lower bound for general DIRK14 and does not
cover proper repeats, fewer proper overlaps, a changed old
decoder, or a moved reverse origin. The real partial
[zero-weight helper fixture](../dirk14-degree-seven-five-shared-erased-third-fixture/README.md)
remains an exact scalar/old/four-row construction; it is
not a completed tableau.

## Shared rank and why the case list is complete

The [actual five-overlap flag](../dirk14-degree-seven-five-shared-first-off-timing/README.md)
first earns the two original off-decoder pivots,
the old print ratio, and the actual dimensions
\((\dim W_{12}^0,\ldots,\dim W_8^0)=(0,1,2,3,4)\).
The eight numerical sites are the two endpoints and the
six Jacobi roots for \(X(1-X)\), with positive whole
weights. This does not turn a split physical weight into
a positive one. The [usable-donor
lemma](../dirk14-degree-seven-five-shared-usable-donor-lemma/README.md)
proves that the first off row needs four previous literal
shared scalar taps at sites where both the actual individual
new weight and the actual shared sixth residual are nonzero.
The two pure inherited sites are always usable, and at
most one share is unusable. It cannot have both a zero
physical weight and a zero residual. Thus the cases are:

| Actual pattern | Necessary order of the exceptional site | Exact exclusion |
| --- | --- | --- |
| One actual shared residual zero, with live new weight | Localized quadratic at the first proper reverse row | [Transfer to the same original fourth scalar gate](../dirk14-degree-seven-five-shared-localized-first-transfer-cap/README.md) |
| One actual new weight zero, with live shared residual | Third proper reverse row | [Undivided quartic cap](../dirk14-degree-seven-five-shared-erased-third-quartic-cap/README.md) |
| Same erased-weight case | Fourth proper reverse row | [Affine raw quartic, then original third marked read](../dirk14-degree-seven-five-shared-erased-fourth-cap/README.md) |
| Same erased-weight case | Fifth proper reverse row | [Raw quintic, then the original third and fourth marked reads](../dirk14-degree-seven-five-shared-erased-fifth-cap/README.md) |
| All shares usable | All five shares before the first off; final appended old site is first among them | [Finite real height algebra](../dirk14-degree-seven-five-shared-first-free-cap/README.md) |
| All shares usable | Same, with final appended old site second, third or fourth | [Three middle free-height positions](../dirk14-degree-seven-five-shared-middle-free-cap/README.md) |
| All shares usable | Same, with final appended old site fifth | [One-control original row obstruction](../dirk14-degree-seven-five-shared-fifth-free-cap/README.md) |

The timing lemma's guarded full-support result excludes
a first off immediately after four shares in the all-usable
case. In the erased case, the donor lemma separates its
zero weight from a zero residual: a lone
physical erasure must precede the first off and can only
be third, fourth or fifth proper. In the residual-zero
case the true first live proper diagonal places the
supported marker first. These alternatives use the original
physical chronology even when weight signs are mixed.

## Replay

The executable checks the immutable full manifests of
the nine mathematical dependencies and replays them in
dependency order, comparing all original output receipts.
The scope argument and dispatch table above are the
logical join; this is not a Lean proof or a search for
counterexamples.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
