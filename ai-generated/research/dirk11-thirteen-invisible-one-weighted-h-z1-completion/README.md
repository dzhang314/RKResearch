# Complete normalized one-weighted-head, one-dirty exclusion

In the characteristic-zero normalized invisible one-numerical cubic-dirty
DIRK11/13 setting with grouped fourth head \(\alpha=0\) and grouped
fourth-head square \(\nu=0\), there is no tableau with \(q=1,z=1\).
Here \(q\) counts numerical labels with a physically nonzero entry of
\(b_i h_i\), not labels with nonzero aggregate. Here \(z\) counts physical
nonzero cubic-dirty rows, not distinct numerical dirty clocks.

The [actual one-dirty census](../dirk11-thirteen-invisible-one-weighted-h-z1-census/README.md)
establishes exactly four distinct nondirty live-\(h\) labels: the physically
weighted one and three \(h\)-only numbers. It works with numerical aliases
of the sole dirty (which has \(h=D=0\)), zero-weight origin, and every
physical weighted-head contour. It does not assume \(L_2(\xi)=0\).
If the true sextic multiplier \(L_2\) is zero, all four heads are ordinary
nonterminal and the census closes that chart. Otherwise let \(k\) count
ordinary nonterminal \(h\)-labels and let \(e\) be 1 if the other
\(h\)-numbers include the numerical terminal (a physical ghost, not \(T\)).
Then \(k\le2\), \(e\in\{0,1\}\), and the other \(4-k-e\) numbers
are genuinely foreign. All possibilities are covered below.

| \(k\) | \(e\) | Exact branch proof |
| --- | --- | --- |
| 2 | 1 | [Two ordinary heads and terminal](../dirk11-thirteen-invisible-one-weighted-h-z1-two-ordinary-terminal/README.md) |
| 2 | 0 | [Both late marks](../dirk11-thirteen-invisible-one-weighted-h-z1-two-ordinary-both-late/README.md) and [an early mark](../dirk11-thirteen-invisible-one-weighted-h-z1-two-ordinary-early/README.md) |
| 1 | 1 | [One ordinary head and terminal](../dirk11-thirteen-invisible-one-weighted-h-z1-one-ordinary-terminal/README.md) |
| 1 | 0 | [One ordinary head and three foreign](../dirk11-thirteen-invisible-one-weighted-h-z1-one-ordinary-three-foreign/README.md) |
| 0 | 1 | [Terminal plus three foreign](../dirk11-thirteen-invisible-one-weighted-h-z1-no-ordinary-terminal/README.md) |
| 0 | 0 | [All four foreign](../dirk11-thirteen-invisible-one-weighted-h-z1-all-foreign/README.md) |

The actual order required throughout is at least eleven under the
normalization. The numerical clocks need not be ordered. The proof
is mathematical with independent exact arithmetic; the native
Lean arithmetic receipts do not assert a new full tableau theorem.

The [\(q=1,z=2\) completion](../dirk11-thirteen-invisible-one-weighted-h-z2-completion/README.md)
and [\(z\ge3\) exclusion](../dirk11-thirteen-invisible-one-weighted-h-z3/README.md)
complete the corresponding \(q=1\) cases. This remains scoped to the
normalized grouped-zero one-numerical-cubic chart. Pointwise-zero
weighted fourth head (\(q=0\)), nonzero grouped head, other cubic
profiles, and arbitrary non-normalized thirteen-stage tableaux
are not excluded by this result. The unrestricted real DIRK11
stage interval stays **13–14**.
