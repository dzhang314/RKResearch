# A dead third debut cannot leave an exterior ghost immediately before its second live row

**Theorem.** In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), suppose eight ordinary nonzero weights, a weighted literal first class, one ordinarily weighted exterior singleton, and a dead third proper retained debut. Then the second proper live row cannot be physical stage \(8\) with its predecessor, stage \(7\), an exterior ghost. In particular, in combination with the [stage-seven second-live exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-stage-seven-closed/README.md), a dead third debut in this chart could only have the first and second proper live rows at physical stages \(7,8\). This does not exclude that last placement, any all-live chart, or the unrestricted real width twenty.

## 1. The two necessary conditions

In the predecessor-ghost placement, the [terminal live calculation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-terminal-live/README.md) gives \(P_{12}(u/r,v/r)=0\), where \(u,v,r\) are the original clocks of the first live, second live, and dead third proper debuts. This is specifically the column-seven resultant for an active physical exterior ghost with the terminal receiver at stage \(8\), not the alternative resultant for two consecutive live raws. The three proper clocks are distinct nonzero roots of the ordinary hull \(W_\theta=J_7+\theta J_6\). The actual fourth proper label \(w\) is also a distinct nonzero hull root: in this one-exterior chart all dirty pairs have a weighted member, and a proper retained debut is the first occurrence of a weighted class, regardless of its own nonzero output weight.

Define the homogeneous polynomial and ordered-role norm
\begin{equation}
 H(u,v,r)\coloneqq r^{12}P_{12}(u/r,v/r),\qquad
 N(\theta)\coloneqq\prod_{\substack{i,j,k\ {\rm distinct}\\ 1\le i,j,k\le7}}
                           H(r_i,r_j,r_k),
\tag{1}
\end{equation}
where \(r_i\) are the seven roots of \(W_\theta\) indexed with multiplicity for symmetric specialization. Its degree cap \(720\) is the prior role bound \(30(7+6+11)\). Symmetry and the fixed leading coefficient of \(W_\theta\) give \(N\in\mathbb Z[1/6435][\theta]\). The actual physical placement gives \(N(\theta)=0\). For the same ordered triple \((u,v,r)\), the [calibrated fourth-debut condition](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-calibrated/README.md#2-a-fourth-debut-polynomial-of-degree-at-most-four) gives the degree-at-most-four quotient \(Q_{u/r,v/r}\) of the division-free row polynomial. It vanishes at \(w/r\). That condition applies also when stage \(7\) is a ghost; it uses the genuine head ratio and the absence of a pair completion before the fourth proper debut.

## 2. Every possible parameter has an integral specialization at 727

At \(p=727\) the \(W_\theta\) leading coefficient is a unit. Evaluate the homogeneous product (1) on all 727 parameter samples, retaining every root index including multiplicity, and verify each split hull by reconstruction. Each interpolation mode verifies all 727 values, including the six beyond what the degree cap needs. Both the finite-difference and the power-sum method give reduced degree exactly \(720\) with leading coefficient \(483\). The eleven reduced factors are distinct and irreducible with degrees \(1,1,3,13,14,17,30,48,72,215,306\). Their exact coefficient digests are in the [replay transcript](replay.txt).

This full reduced degree, together with the characteristic-zero degree cap, gives a \(727\)-unit leading coefficient of \(N\). The actual \(\theta\) is algebraic and integral at any extension of the \(727\)-adic place: a pole would make the leading term of \(N(\theta)\) of strictly smaller valuation than all lower terms. Extend a place to the actual clocks and tableau coefficients. All original proper roots are integral, since the hull is monic after a unit rescaling. The reduced parameter is a root of one of the eleven factors and can be treated in that factor's own finite field. The exact checks verify that all eleven corresponding proper hulls are square-free with unit constant coefficient, so reductions of the proper clocks are nonzero and distinct, and \(r\) is a unit.

## 3. The unique ordered role and the fourth obstruction

For a factor field \(\mathbb F_{727}[T]/(f)\), set \(t=T\bmod f\). The root \(t\) of the reduced norm is simple, and its proper hull has seven simple roots. Lift them formally in \(W_{t+Y}\) over the algebraic closure of the residue field. A vanishing ordered \(H\)-role contributes at least one power of \(Y\) to (1), and the simple-root order is exactly one. Thus there is exactly one vanishing ordered triple, which Frobenius fixes coordinate by coordinate. Consequently all three entries are linear roots of \(W_t\) in the factor field itself. This is the [same exact simple-role argument as for the stage-seven closure](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-stage-seven-closed/README.md#3-the-unique-ordered-triple-is-in-the-factor-field). It does not presume that the fourth root or any unused proper clock is in this field.

In each factor field, obtain the linear roots of \(W_t\), enumerate their ordered triples, and check that exactly one has \(H=0\). Compute the calibrated fourth polynomial with this triple, normalizing by the unit \(\bar r\). The computation verifies the ordinary-root differences and both normalized primitive head values are nonzero; all fixed integral denominators are units. Divide \(W_t(\bar r x)\) by the three factors for \(\bar u/\bar r,\bar v/\bar r,1\). Its remaining degree-four polynomial is coprime to the calibrated fourth quartic in all eleven fields. Hence it has no common root even in a residue extension, in particular not the actual normalized fourth label \(w/r\). This gives the desired contradiction.

## Replay

The replay reuses the pinned fourth-quartic calculation and checks both the direct homogeneous norm and a separate ratio/Horner evaluation with zero-endpoint handling. The field proof uses only the factor fields for the eleven checks; it neither searches field elements nor constructs splitting extensions for these fields.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
