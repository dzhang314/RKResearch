# Minimum 21 in the all-live restored pure-vertical proper-pair fold

Over the reals, this particular **eight-old** fold with
a restored three-copy degree-five decoder, exactly one
proper repeated pair off the old copies, all individual
new weights nonzero, and pure vertical \(G=D_2\), has
minimum physical width **21** for ordinary order fourteen.

The old part has the exact evaluation/primitive copies
at \(1,a,b\) in reflected coordinates, old size-six
defect line restored by \(N\sigma=B^2\), full old
size-seven \(U=BP_3\), and no output weights on other
old rows. All new clocks are disjoint from those old
copies. Pure vertical \(G\) means its only support is
the two physical coordinates at the one repeated
proper label with opposite nonzero components. These
are essential architecture hypotheses. The unrestricted
real DIRK14 interval is **not** changed by this result.

## Width at most twenty is impossible in this architecture

If there are at most eleven physical new slots, the
[original rank-stall and scalar-compression theorem](../dirk14-three-copy-forced-rank-four-flags/README.md)
excludes order fourteen, without fixing a low flag
or a sign. At twelve new slots it forces \(D_0=D_1=0\)
and the genuine \(D_2\ne0\), and yields the exact actual
grade ranks \(8,9,10,11,12\).

In the stipulated localized branch,
the [forced vertical theorem](../dirk14-three-copy-forced-vertical-quadratic/README.md)
forces the earlier physical copy to be the first
proper reverse label. Normalize that clock to \(1\).
All weights are live, so the actual original
deweighted row equations apply, with \(C,R\) at
most quadratic and \(h=0\) at the first copy.
In particular \(g_1=1/6\). The vertical support
gives
\[
       \delta=g_2-g_1=-g_1\,\frac{w_1+w_2}{w_2},
\]
so the scalar pool vanishes exactly when
\(\delta=0\). This test concerns the two actual
weights, not a proposed averaged row.

| Return case | Exact obstruction |
|---|---|
| Zero scalar pool, any placement | The [all-timing zero-pool cap](../dirk14-three-copy-vertical-zero-pool-all-timing-cap/README.md) excludes a fourth exterior proper row. This retains its positive scalar-attached six. |
| Nonzero pool, no earlier exterior | At the second copy the original inputs \(Y,Y^2\) agree on all available labels \(0,1\). The scalar reads therefore give \(1/2=1/3+g_2\), forcing \(\delta=0\). |
| Nonzero pool, one earlier exterior | The [one-between cap](../dirk14-three-copy-vertical-quadratic-one-between-cap/README.md), with the [correct original \(Yh\) self replay](../dirk14-three-copy-vertical-quadratic-one-between-erratum/README.md), excludes the next separated sixth physical row. |
| Nonzero pool, two earlier exterior labels | The [after-two cap](../dirk14-three-copy-vertical-after-two-cap/README.md) excludes the next separated sixth physical row, using the true \(Yh\) equation and every scalar pole. Its positive five-row prefix remains valid. |
| Nonzero pool, at least three earlier exterior labels | The [after-three cap](../dirk14-three-copy-vertical-after-three-cap/README.md) excludes the return after three. The same prior exterior equations prevent waiting until a fourth exterior, before any actual return. |

A twelve-new-slot fold with exactly one
proper pair has nine other distinct proper
labels, in addition to the reverse-zero
label and the two copies. None of these
local exits can describe a complete
twelve-row block. This exhausts all
placements and scalar pools within
the stipulated **all-live pure vertical** case.

## Real width twenty-one attains the architecture bound

The [exact restored width-21 tableau](../dirk14-twenty-one-restored/README.md)
uses that same eight-row old decoder,
thirteen individually live new weights,
one true proper pair, disjoint old and
new numerical sites, and the actual
forward restoration of \(\sigma\).
Its original \(D_2\) is the nonzero
localized vertical pair. Its real
existence, causality, and every ordinary
order-fourteen condition have been
verified in that packet; it also has a
strict real order-fifteen defect. Thus
the architecture lower bound is attained.

This proof leaves diffuse nonzero
\(G\) pools, zero individual new
weights, more repeats, old/new
overlap, and different decoder or
restore hypotheses outside. A
twenty-stage DIRK14 method not
satisfying this architecture remains
open under this result.

## Replay

The replay verifies the exact public
constituent manifests and the small
stage-count and immediate-repeat
dispatch. The cited constituent
replays separately check the exact
rooted, polar and original scalar
arithmetic.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
