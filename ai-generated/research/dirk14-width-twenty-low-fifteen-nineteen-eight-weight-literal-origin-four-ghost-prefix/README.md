# The two-exterior chart has just two four-ghost prefix layouts

Consider the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and two weighted exterior singleton raws. Then the four unweighted exterior raws occupy physical positions \(2,3,4\) and exactly one of \(5,6\). The first nonzero-clock raw outside these ghost axes is the other of \(5,6\), and the second distinct such proper clock debuts at stage \(7\). The retained chronology here includes the first raw of the unweighted dirty pair, unlike the retained base-live chronology after projection along the full mask. No claim is made that the ghost clocks themselves are distinct or nonzero.

## 1. Three ghost raws before the first retained proper clock

By the [two-exterior invariant flag](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md#1-the-actual-one-clock-cut), \(U=F_6^0\) is the span of the four physical unweighted exterior axes, and \(F_3,F_4,F_5\subset U\). Let \(R\) be the first nonzero-clock raw outside these axes, and write \(r=c_R\ne0\). All earlier non-ghost clocks are zero.

The genuine scalar primitive defects \(A p(\mathbf c)-\mathcal Jp(\mathbf c)\) belong to \(F_{j+1}\) for scalar \(p\) of degree at most \(j\). Thus the actual row \(R\), not a projected or pooled row, integrates \(\mathcal P_4\) exactly to its own clock, since \(F_{j+1}\subset F_5\subset U\) for \(j\le4\). Suppose at most two ghosts precede \(R\). If there are fewer than two distinct earlier ghost clocks different from \(0,r\) with nonzero actual taps, every clock read with nonzero coefficient lies in \(\{0,r,u\}\) for some \(u\). The degree-four probe \(x(x-r)(x-u)^2\) vanishes at all those clocks, but its primitive at \(r\) is nonzero: \(x(x-r)\) is negative on the open segment joining \(0,r\), and squaring the remaining factor cannot make the integral zero. Orientation for \(r<0\) merely reverses the sign of the integral. Hence precisely two earlier ghosts must occur, at distinct clocks \(a,b\) different from \(0,r\), with nonzero taps from row \(R\). This also excludes zero or repeating ghost clocks in this two-raw alternative.

Let \(i\) be the earlier of these two ghosts, with clock \(a\), and let \(j\) be the other, with clock \(b\). All physical clocks before \(i\) are zero. The original \(C(2)\) identity in the [normalized rank flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-zero-pool-all-pairs/README.md#1-all-genuine-fifth-inputs-are-constant-on-each-dirty-fibre) gives \(A_{ii}a=a^2/2\). Define the true grade-three pure column
\[
         \mathbf g\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3 .
\]
Consequently \(g_i=a^3/6\ne0\). The two genuine pure advances \(A\mathbf g\in F_4\) and \(AC\mathbf g\in F_5\) are zero at \(R\). Since \(\mathbf g\) is supported on exterior ghosts, these say
\[
          A_{Ri}g_i+A_{Rj}g_j=0,\qquad
         a A_{Ri}g_i+b A_{Rj}g_j=0 .
\]
The distinct clocks force \(A_{Ri}g_i=0\), contradicting the earned nonzero factors. Thus at least three ghost raws precede the first retained proper raw. The argument used the actual row and its diagonal as a possible tap at \(r\); it did not impose strict lower triangularity on \(A\).

## 2. The fourth ghost must precede the second distinct retained proper clock

Write \(l\) for the physical index of the fourth, hence last, exterior ghost. The physical axis \(\mathbf e_l\) cannot belong to \(F_4\). If it did, \(A\mathbf e_l\) would belong to \(F_5\subset U\), so its column would vanish at all non-ghost raws. Every other ghost precedes \(l\), so all remaining retained taps into this column are zero by lower triangularity. Deleting the zero-weight row and column preserves all rooted elementary weights, by induction over extension and rooted sum on the retained raws. This contradicts the [original nineteen-stage exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).

The actual flag has \(f_4=2\) by [the genuine outgoing rank step](../dirk14-width-twenty-low-fifteen-nineteen-seven-zero-pool-all-pairs/README.md#1-all-genuine-fifth-inputs-are-constant-on-each-dirty-fibre). Therefore the projection of \(F_4\) onto the first three ghost coordinates is injective: a kernel vector would be supported on \(\mathbf e_l\). Let this two-dimensional restriction be \(V\subset\mathbb R^3\). At any non-ghost row before \(l\), the three taps into those ghost coordinates annihilate \(V\), since \(AF_4\subset F_5\subset U\); no fourth-ghost tap is physically available. Thus all of these tap rows lie on one fixed line in the dual of the three ghost coordinates, with no restriction on equality of ghost clocks.

Suppose two distinct nonzero retained proper clocks \(r,s\) both debuted before \(l\). Use
\[
                        p\in x(x-r)(x-s)\mathcal P_1 .
\]
At the two actual debut rows of \(r,s\), all retained taps including the diagonals see zero, since prior retained clocks are all in \(\{0,r,s\}\). Their two tap sums on the three ghost coordinates therefore give a map of rank at most one on this polynomial family. But the actual \(C(5)\) identities at the two rows say the outputs are \((\mathcal Jp(r),\mathcal Jp(s))\), a rank-two map: a kernel primitive of degree at most five would have three distinct double roots at \(0,r,s\), so would be zero. This contradiction puts the fourth ghost strictly before the second retained proper clock.

## 3. Physical positions, including the possible clock coincidences

The literal first class is weighted and at zero. The only unweighted dirty class has the active mask clock \(\sigma\ne0\), by the [rank-five one-cut prefix](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md#3-prefix-mask-compensation-and-first-possible-completion). The ordinary weighted clocks are distinct, so a second weighted exterior zero is impossible. An unweighted exterior zero is a ghost, not a retained row. Thus the only possible extra non-ghost raw at zero is the helper of a weighted dirty origin pair. Before the second distinct nonzero retained clock this would be a pair completion before the fourth proper **weighted** class debut, which [the strict-prefix lemma](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-exterior-ghost-tail/README.md#3-all-exterior-ghosts-are-early-in-the-specified-all-live-cases) excludes.

Before the second distinct nonzero retained clock, any extra retained raw at the first proper clock similarly either completes a pair or belongs to a different class with the same proper clock. The only possible latter coincidence is \(\sigma\) shared by the unweighted dirty pair and a separately weighted exterior singleton: the seven dirty labels are distinct and the weighted labels are distinct. Such an exterior raw is itself ordinarily weighted and would occur before the fourth proper weighted class debut, contradicting the early-live consequence in the same strict-prefix lemma. More explicitly, with only one nonzero retained clock so far, distinct weighted labels allow at most one proper weighted class to have debuted there. Hence this is an actual ordinal obstruction, not a presumption that the dirty and weighted clocks are disjoint. Both possibilities for an extra retained raw are excluded.

There are therefore no extra non-ghost raws after the literal origin and before the first distinct proper retained clock, nor between the first two. At least three ghosts must occur before the first; all four must occur before the second. Thus positions \(2,3,4\) are ghosts, positions \(5,6\) comprise the last ghost and the first proper retained raw in either order, and position \(7\) is the second proper retained debut. This leaves both layouts open and does not move any physical stage.

## Replay

This is a source-only physical prefix theorem. The replay verifies the six-grade flag, early-live, chronology, and original nineteen-stage endpoints; it does not rerun any finite-field sweep.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
