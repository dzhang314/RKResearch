# The universal base locus of the fixed marker line equations

**Proposition.** Three independent fixed marker directions already detect exactly the locus where **every** such direction passes the low-degree triple equations. This is a statement about those necessary equations, not any physical rank, and applies before any chart exclusion. The published eight-overlap receipts yield a small test of whether that same base set explains the observed support. This is source only; the test is not executed or presumed here. Unrestricted real ERK12 remains **19–20**.

## 1. Three directions suffice to characterize the common base

Use the [global coefficient associations](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-zero-pivot-guard-removed/README.md), not any pivot-unit conclusion at an actual rank-zero point. The three primitive triples in the [global TRIPLES receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt) have \(\bar\Delta_i=(1,24,33)_i\Delta\) with \(\Delta=\bar\Delta_A\). Multiply the second and third equations by \(2\) and \(10\), respectively, and set
\[
             u=(\bar U_A,2\bar U_{B_1},10\bar U_{B_2}),\qquad
             v=(\bar V_A,2\bar V_{B_1},10\bar V_{B_2}).
\]
For a fixed multiplier line \(\ell\) the necessary equations are now
\[
      \Delta\, (A(\ell),B_1(\ell),B_2(\ell))
                      =u B_3(\ell)+v B_4(\ell).
\]
The five reads are a linear isomorphism with the fixed quintic quotient coefficients. Work over the common geometric field containing both chosen nonmidpoint markers \(a,b\), and consider these three directions:
\[
          \ell_a,\quad \ell_b,\quad
          L_{a,a'}=w\,\ell_a-\ell_{a'} ,
\]
with the third as in the [ordered rank-two construction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-oriented-line-orbits/README.md). Their vectors are independent: evaluating at the slots \(b,a',a\) yields three pivots in succession since the omitted-slot polynomials vanish outside their own supported slots. For this argument \(a\) may be either plus root and \(b\) either minus root; the intra-plus coefficient \(w\ne0\) makes its second slot visible under either conjugate choice.

If all three directions satisfy the equations at one pair and \(\Delta\ne0\) there, the solution vectors lie in the graph of the displayed map from two high coefficient coordinates. That graph has dimension two, impossible for the three independent directions. Thus \(\Delta=0\). The \(B_3,B_4\) reads of \(\ell_a,\ell_b\) are \((a+21,1),(b+21,1)\), independent since \(a\ne b\). The now zero left sides force \(u=v=0\). Conversely \(\Delta=u=v=0\) makes the equations hold for **every** line. Hence the intersection of those three geometric line-equation supports is exactly the universal base set
\[
                            \Delta=u=v=0.
\]
The condition does not, by itself, imply the evaluated canonical matrix vanishes: these are syzygy polynomials. The independently verified zero-matrix entries matter when removing a pair from an actual nonzero-rank chart.

## 2. Exact scope of the suggested very small check

The clean [plus rank-one](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/receipt.txt), [minus rank-one](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-minus-orbit-scale-envelope-selector/receipt.txt) and [intra-plus rank-two](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-intra-plus-scale-envelope-selector/receipt.txt) lines each retained eight scales from the exact envelope, no vertical component, eight geometric pairs before subtraction and zero afterward. Their allowed scale sets are the same: the printed intersections with the distinct \(\Delta\)-record scale factors DELTA1, DELTA2, DELTA4 and DELTA5 already cover all eight allowed scales. But the receipts do **not** print the removed pairs, and a scale count plus a pair count is not proof that each line attained the same \(r\) at that scale. Do not identify the pre-subtraction supports solely from these counts. In particular the earlier midpoint projection used a broader pre-envelope guard and reported twelve pre-subtraction pairs; it is not a premise here.

The [old direct canonical zero-matrix receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt) verifies these eight specific canonical \(M=0\) pairs:
\[
\begin{array}{c|c}
r=0 & q_0(T)=T^4+7T^3+28T^2+16T+10\\
r=2 & q_2(T)=(T+9)(T+14)(T^2+23T+45).
\end{array}
\]
No roots are repeated or implicit other points: these are four distinct old geometric support factors with simple named \(r\). The [exact scale-union theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts/README.md) guarantees the indicated scales lie in the common allowed envelope.

A tiny check requiring no other arithmetic would read the 324 pinned global triple bytes and, for each of \(\Delta\) and the six coordinates of \(u,v\), evaluate its coefficient polynomial at \(r=0\) and \(r=2\). Divide the former by \(q_0\) and the latter by \(q_2\) over \(\mathbb F_{47}[T]\), recording **all fourteen remainders**. Their numerator degree is at most eleven and their monic divisor degree is four. This does not require any field factorization, canonical reconstruction, or old-stage check. It must stop without the following conclusion if even one remainder is nonzero.

If all fourteen vanish, the eight explicit pairs are universal base points. Hence they are contained in the pre-subtraction set of every fixed line evaluated on the exact scale envelope. The three independent already-verified tests each have exactly eight geometric pairs there, so their whole observed supports are then those very same eight pairs. The universal base set on the allowed scale envelope also has exactly those eight pairs, because it is contained in each completed line test. This identifies an observed pattern through an exact small identity, not numerical matching of counts. It still does not exclude additional points on **other** line equations, and may not remove an entire scale: a distinct \(r\) on a base scale remains possible unless its actual line or another exact constraint excludes it.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
