# Nine ordinary weights cannot contain a cancelling clock pool

**Theorem.** In the normalized real width-twenty order-fourteen DIRK seven-pair chart with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), nine ordinary nonzero weights cannot have a numerical clock whose ordinary pool cancels. Here a cancelling pool is an actual nonempty set of nonzero ordinary weights at one numerical clock with sum zero. This includes a cancelling pool at clock zero. Repeated clocks with nonzero pools reduce to the previously studied eight-weight cases as described below; this does not assert their unconditional exclusion.

## 1. The only possible cancellation would be at the literal origin

Ordinary degree-thirteen exactness requires at least seven nonzero numerical pools: if there were at most six, the square of their monic support polynomial would have degree at most twelve and positive integral, but quadrature zero. A cancelling pool uses at least two nonzero physical weights. With nine weights there are thus exactly seven nonzero pools, each from a single weighted raw, and two other weighted raws with opposite weights at the cancelled clock. In particular no second cancellation or other weighted repetition is possible.

The seven ordinary support clocks are the proper Gauss-seven nodes: their monic hull is orthogonal to \(\mathcal P_6\) by testing that hull times a polynomial of degree at most six. All seven clocks lie strictly between zero and one. The [actual mask flag and count](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md#1-the-actual-mask-and-number-of-weighted-raws) give \(k=4\) and weighted literal first class when there are nine ordinary weights. Its literal first raw is weighted: if its later peer alone carried the weight, both raws would be zero on the genuine head in \(F_6\), contrary to their nonzero pair difference. The literal first clock is zero, so its weight cannot be in the seven proper Gauss pools. Thus there are two actual weighted raws at zero: the literal first and one later weighted zero raw in a separate actual class. They cannot be the same dirty pair, which carries at most one ordinary weight in the normalized chart.

## 2. Use the eight actual weighted coordinates after the literal first

The rank-four identities \(K=F_6^0,\ F_5\subset K\) and the actual head with nonzero pair differences apply here without assuming distinct weighted clocks. Use the same physical mask projection as in the [rank-four fourth-obstruction proof](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md). After subtracting its two head-profile columns, any grade-seven remainder has zero \(q\)-profile; it agrees on every pair and is zero at the literal first raw. It projects to zero on the masked classes and has no residual on the literal origin class, including any peer in that class.

For the ordinary grade-seven pairings with scalar degrees through six, the first raw contributes zero because its **value** is zero, not because its weight is zero. The later weighted zero raw contributes with its own nonzero physical weight, not the zero numerical pool. Thus there are eight distinct residual coordinates for the weighted Vandermonde equations: the seven proper Gaussian weighted raws and the later zero weighted raw. These equations have rank seven and their annihilator is the barycentric line on that eight-node set. It follows that the projected grade-seven trace is contained in \(\mathbf h\mathcal P_1(C)+\mathbb R\mathbf v\) as in the fourth proof. The value \(v_0\) on the later weighted zero class is nonzero; explicitly it is the barycentric coefficient at zero divided by that later raw's nonzero weight. The remainder agrees on the two raws if that class is a pair. This does not identify either zero class with the numerical clock pool.

For a proper Gaussian node \(r\), let \(Q_r(x)=\prod_{\rho\ne r}(x-\rho)\), the product now over the other six proper Gaussian nodes. Its true ordinary weight is \(b_r=\mathcal JQ_r(1)/Q_r(r)\). The barycentric coefficient for \(r\) on the eight residual nodes is \(1/[rQ_r(r)]\); consequently
\[
                 v_r=\frac{1}{r\,\mathcal JQ_r(1)}
                     =\frac{1}{\mathcal J(xQ_r)(1)}.
\tag{1}
\]
The last equality follows by integrating \((x-r)Q_r(x)\), the monic Gaussian hull. Formula (1) is exactly the **proper** \(v\)-normalization of the [verified Gauss-seven degeneration in the separate-weighted-zero proof](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-separate-weighted-zero/README.md#2-nonzero-specialization-radau-and-lobatto). No degeneration of the actual later zero weight is made, and neither cancelling weight occurs in (1).

## 3. The fourth determinant gives the contradiction

In the rank-four fourth proof, the degree-five mask cut up to the first two nonzero base-live debuts uses \(F_5\subset K=F_6^0\) and \(\pi F_6=\mathbb R\mathbf h\). Any base-live occurrence at numerical zero is harmless to those scalar probes, all of which vanish there. Subsequently the degree-six scalar probes vanishing at zero and the first three proper debuts have arbitrary three primitive values there by the four-double-root proof. The trace just established gives exactly the same invertible three-column evaluation. Thus no pair completes before the fourth proper debut. Moreover the later weighted zero **class** cannot debut before the fourth, since its scalar primitive is zero while its nonzero \(v_0\) has a freely variable coefficient. This rules out its earliest raw, not just its weighted raw.

Those are all the inputs of the parent's actual fourth scalar and marked equations. The marked prefix has no completed mask classes or additional base-live zero class, and the literal first head is zero. Hence the same fourth coefficient determinant must vanish on the first four proper Gaussian roles with (1). The exact replay for Gauss seven checks all \(840\) ordered proper roles at \(3877\) and \(6709\), with unit node differences and (1) denominators, and their fourth determinants are all nonzero. The real Gaussian nodes are integral at these places and reduce distinctly. This excludes their actual characteristic-zero role, independently of the two cancelled ordinary weights.

## 4. What remains of repeated nine weights

If no pool cancels, then seven numerical weighted clocks are impossible by repeated application of the [ordinary concentration theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-distinct-clock/README.md): it concentrates each nonzero pool to one physical weight and reaches the excluded seven-weight chart. If there are exactly eight numerical weighted clocks, apply that theorem to the single repeated pair. Its rank and normalization proof preserves order fourteen, physical width and clock chronology, all four ranks including full \(E_{12}\), seven opposite-\(q\) pairs with nonzero head differences, and the clean supported-profile flag. Thus its output is an actual normalized tableau to which the mask theorem applies, not a formal quadrature pooling.

If the repeated clock is off zero the shear does not touch the literal origin class, so its output is the eight-weight case with the literal origin weighted. If it is at zero, the earlier repeated raw is the literal first. The ordinary shear leaves the later raw weighted. When the later raw is exterior the signed pair coordinates are unchanged, so the literal first class is unweighted. When the later raw is dirty the literal first was exterior, and the corrective signed concentration moves the new signed entry at the first raw onto the later original helper; the first raw is again exterior and unweighted. In either case the output has the separate weighted-zero class.

The established eight-weight results therefore give a finite necessary one-parameter locus for the pooled ordinary grid in the eight-clock repeat case, and in particular exclude the pooled Radau grid. They do **not** yet exclude every eight-clock noncancelling repetition. Nine distinct weighted clocks are separate from this dispatch.

## Replay

This is a symbolic reduction with the pinned mask, rank-four, ordinary-concentration, and exact Gauss-seven inputs. The replay verifies their manifests. No new finite arithmetic or Lean-native result is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
