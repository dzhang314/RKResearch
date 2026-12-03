# A singleton cannot appear early in the four-blind, nine-clock census

Retain the original hypotheses of the [real width-25 uniform zero-pool census](../erk16-width25-eighth-nine-uniform-zero-pool-rank-census/README.md): an explicit order-sixteen tableau with \(f_8=9\), two numerical first reverse-seed labels with \(E_7\) uniform on their full physical fibres, zero numerical pools of the cyclic row \(\mathbf h\) on the 23-stage crop, and no retained nonzero output weight after the last \(h\)-site. Consider its two four-blind cases, \((m,d)=(18,4),(19,4)\).

The previous [nine-pair chronology theorem](../erk16-width25-nine-h-pairs-cardinal-chronology/README.md) applies to *both* cases after the precise identification of their nine clock blocks below. In the first case there are eight ordinary pairs and a singleton. In the second there are eight ordinary pairs and one triple; in a specified physical ordering, the triple behaves as a singleton for the same calculation. The clock zero is already revealed at the first stage. A regular pair is revealed at its first occurrence and completes at its second. Only completions at **nonzero forward clock** are counted.

**Singleton theorem.** If \(z\ne0\) is a singleton clock in this description, then it can appear only as the **eighth or ninth distinct clock**. No nonzero block can complete before eight clocks are revealed. If \(z\ne1\), at most one nonzero block completes before all nine have been revealed. If \(z\) appears eighth, it is that unique early completion. When \(z=1\), it appears ninth; the upper bound of one prior completion is not claimed.

Apart from at most **49 real grid parameters**, \(z\) must appear ninth and **no** other nonzero block can complete before it. The eight-pool Gaussian grid satisfies this sharper result. The exceptions consist of two disjoint sets of 24 real roots and the parameter \(-1\); these are necessary candidates, not exhibited methods.

If the singleton is the origin, or the triple cannot be treated as a nonzero singleton, the previous nine-pair conclusions still hold for the effective blocks: no nonzero completion before seven distinct reveals; if one completes with only seven revealed then none other completes before the ninth; at most two nonzero completions before ninth unless the last new clock is 1. These local timing statements exclude neither 25 stages nor an entire census case.

## 1. Identify the nine blocks in the original crop

Write \(H\) for the four literal blind axes, \(U=F_6\cap\ker D\) for the five-dimensional invariant space from the census, and \(D\) for the signed sum on each numerical \(h\)-fibre. On an \(h\)-pair, \(D\mathbf u=0\) says that the two values of \(\mathbf u\) agree. Every \(\mathbf u\in U\) is zero at each nonzero retained output weight and at the literal first stage. The quotient \(U/H\) is a clock eigenline; in particular its coordinates off \(H\) are supported on just one numerical clock.

**Eighteen \(h\)-sites.** The only position \(j\) outside the nine \(h\)-pairs and the four blind axes is either the literal first stage, or has nonzero ordinary weight. Thus \(U\) is zero there. Its line modulo \(H\) must be the constant vector on a single ordinary-weight-zero \(h\)-pair. Both entries there are nonzero and equal in a generator of the line; subtracting the four axes realizes that constant-pair vector in \(U\). Disregard this pair. In the full \(\ker D\), values are constant on every pair and unrestricted at the other positions. Its quotient by \(U\) is therefore exactly evaluation on the eight other physical pairs and \(j\). Clock multiplication on this quotient is cyclic of dimension nine by the census. The nine clocks just obtained are consequently distinct and are exactly the roots of the census polynomial \(G\). This simple quotient argument does not assume that the discarded pair has a ninth or a tenth distinct *numerical* clock. The true origin cannot belong to the discarded pair. If \(c_j=0\), \(j\) is the literal first stage, since no other retained block has clock zero.

**Nineteen \(h\)-sites.** All positions outside \(H\) are \(h\)-sites; hence the true origin is an \(h\)-site, and there is no other source of ordinary weight. If nine numerical pools are nonzero, their nine \(h\)-labels are exactly the roots of \(G\). If eight are nonzero, they are the eight shifted Gaussian nodes, none zero; the ninth \(h\)-label is the literal origin. Again the nine labels are the nine roots of \(G\), and **every nonorigin \(h\)-label has a nonzero ordinary pool**. On each nonorigin ordinary pair, \(U\) is zero by equal values and a live weight; on a possible origin pair it is zero by equal values and its first entry. Thus \(U/H\) is supported on the triple. Subtract \(H\) to choose an actual generator \(\mathbf u\) there. Its three signed entries sum to zero under \(D\) and all three \(h_i\) are nonzero, so \(\mathbf u\) has at least two nonzero entries. A nonorigin triple therefore has **exactly one** live ordinary weight; its other two entries of \(\mathbf u\) are nonzero. Whether the triple is at the origin or not, \(\mathbf u\) is not constant there (zero at a live weight, or zero at the literal first stage).

## 2. The one scalar error term, now allowing the extra line

Take the same \(\mathbf w\in F_5\) as in the [nine-pair proof, Section 1](../erk16-width25-nine-h-pairs-cardinal-chronology/README.md#1-a-primitive-condition-at-each-completed-pair), so \(D\mathbf w\) is nonzero on all nine \(h\)-labels. The ranks of the census give \(F_k=U+\mathbf w\odot\mathbb R[X]_{\le k-5}(\mathbf c)\) for \(6\le k\le8\), by taking successive clock marks and applying \(D\). The computation of \(E_9^\perp=\mathbf h\odot\mathbb R[X]_{\le3}(\mathbf c)\) is unchanged. Thus \(E_9\) is the direct sum of scalar polynomials through degree eight, \(U\), and the first five marks of \(\mathbf w\) (powers zero through four): compare the 19 dimensions and apply \(D\) to the marks. The degree-two partner identity \(\boldsymbol\beta\odot\mathbf w=\mathbf h\odot P_2(\mathbf c)\) and zero \(h\)-pools imply that all scalar moments of the head term vanish. All scalar moments of \(U\) vanish as well because \(U\) vanishes at every nonzero weight. Since \(U,\mathbf w\) vanish at the true origin, the very same original order-sixteen comparison gives the scalar component of any pure \(F_9\) vector as a multiple of \(XJ_7(X)\), with \(J_n\) the Jacobi polynomial for weight \(X\) on \([0,1]\), normalized by \(J_n(1)=1\).

For an input scalar polynomial \(p\) of degree at most eight, use the true matrix advance and subtract its primitive evaluated at the clocks. The scalar component of the difference is \(\kappa[X^8]p\) times \(XJ_7(X)\), for a single common \(\kappa\): inputs through degree seven have error in \(F_8\). Adjusting the input by any vector in \(U\subset F_6\) changes its advance only by an \(F_7\) term and so does not change this scalar coefficient.

For a completed nonorigin block at \(a\) and still-unrevealed grid label \(v\), choose \(p(X)=G(X)/(X-v)\). Clear its values on \(H\) before taking the strict advance. In the eighteen-site case clear the discarded pair as well using its constant vector in \(U\). At the two members of any regular completed pair the advance now vanishes: all earlier effective inputs are at roots of \(p\). The \(\mathbf w\)-values there differ, and \(U\) is zero there, so the scalar error is determined. At the singleton \(j\) both \(U\) and \(\mathbf w\) vanish: the latter follows from the partner identity for a nonzero weight and from purity at the literal origin otherwise. The same conclusion follows at its single row.

In the nineteen-site case the basic incidence at an entire completed triple follows by evaluating all three rows. The columns \(\mathbf 1,\mathbf u,\mathbf w\) on that triple are independent: \(D\) kills the first two, does not kill the third, and \(\mathbf u\) is nonconstant. Again the scalar error is determined. In all these cases this gives the previous common value
\[
 \frac{1}{aJ_7(a)}\int_0^a \frac{G(X)}{X-v}\,dX=-\kappa .
 \tag{1}
\]
No physical grid root different from zero is a root of \(J_7\). The previous row/column collision results therefore apply without changing their polynomials.

There is a useful sharper convention for a **nonorigin triple**. At its unique live stage, \(\mathbf u\) and \(\mathbf w\) both vanish: the partner identity at a dead stage forces \(P_2\) zero at that numerical label and hence \(\mathbf w\) zero at its live weight. Declare the triple revealed at the earlier of **the live stage and the second dead stage**, and completed at the live stage. Before its effective reveal at most one dead member has been seen; subtract a suitable multiple of the actual \(\mathbf u\) to clear that single input when necessary. Thus it counts as a singleton if its live stage is first or second physically, and as a pair (revealed at the second dead stage, completed at the third, live stage) otherwise. Formula (1) still holds with this convention: when \(v\) is elsewhere the input \(p\) vanishes on the triple, and when \(v\) is the still-unrevealed triple there is at most one dead input to clear. These operations never change the scalar coefficient or the inputs on other blocks.

## 3. At a nonorigin singleton the diagonal value is also determined

Put \(a=v=z\) in the same calculation. For a literal singleton its strict advance at itself vanishes: its own single potentially nonzero input has not entered yet. For a triple acting as a singleton the live member has at most one earlier dead member: clear it using \(\mathbf u\). Consequently
\[
 \frac{1}{zJ_7(z)}\int_0^z\frac{G(X)}{X-z}\,dX=-\kappa .
 \tag{2}
\]
Thus an unseen label after the singleton must agree with its diagonal **row** value; each earlier completed nonzero block must agree with its diagonal **column** value (the singleton was then effectively unseen). This is more information than just (1) at distinct roots.

Use the same grid parametrization \(G/X\propto J_8+\theta J_7\) and
\(Q_b(X)=[J_7(b)J_8(X)-J_8(b)J_7(X)]/(X-b)\). Let \(I(b)=2520\int_0^b XQ_b(X)\,dX\). To check whether a diagonal value equals an off-diagonal one, substitute \(I(b)/b^3\) and \(I(b)/(bJ_7(b))\), respectively, in the previous degree-seven row and column value polynomials at fixed node \(b\), and clear the seventh power of the denominator. Up to nonzero constants, the two integer polynomials obtained are
\[
 \begin{aligned}
 b^{14}W(b) S_{\rm row}(b),\qquad
 b^7(b-1)^7J_7(b)^6 W(b) S_{\rm col}(b),\\
 W(b)\coloneqq J_7(b)J'_8(b)-J_8(b)J'_7(b).
 \end{aligned} \tag{3}
\]
The Wronskian has no real roots. Each \(S\) is square-free of degree 84 with precisely 24 real roots. Eliminating \(b\) against \(J_8(b)+\theta J_7(b)\) gives two degree-84 square-free parameter polynomials with precisely 24 real roots each. They are coprime, exclude \(-1,8/9\), and are coprime to *both* older off-diagonal double-value parameter polynomials of degrees 204 and 210. All assertions here are exact in characteristic zero; coefficient lists of the two \(S\)'s are included.

The seven other grid roots are simple, so their values are individually analytic functions in a neighborhood of the physical parameter node \(b\). A simple zero of a diagonal substitution in (3) allows equality to **at most one** of the seven other values: two equalities would give a zero of multiplicity at least two in the product. Leading coefficients do not vanish on this chart.

* A nonzero singleton therefore has at most one still-unseen label at its reveal. If it is eighth, its parameter belongs to the row-84 set. An earlier nonzero completion would require the disjoint column-84 set or \(z=1\). Any other completion between this singleton and the ninth reveal would force a repeated column at the last missing label, hence the disjoint column-210 set or the Lobatto parameter \(-1\). None can occur.
* If the singleton is ninth and \(z\ne1\), any earlier completion puts the parameter in the column-84 set, and there is at most one such completion. It cannot occur with two other clocks still unseen, by coprimality with the older row-204 set and exclusion of \(-1\).
* If \(z=1\), its parameter is \(-1\); (3) excludes any other unseen label at its reveal. Earlier nonzero completions at other nodes of this grid require at least eight reveals by the previous row theorem. The endpoint column is allowed its genuine higher multiplicity.

Lastly the Gaussian value \(8/9\) belongs to neither exceptional set and is not the Lobatto endpoint, proving the stated sharper Gaussian chronology.

## Exact replays

Run alongside the [nine-pair packet](../erk16-width25-nine-h-pairs-cardinal-chronology/README.md). The first script uses python-flint for exact Jacobi division, diagonal substitution, factor identities, characteristic-zero resultants and gcds, square-freeness, and Sturm counts; it compares both node polynomials to the supplied coefficient files. The second computes the relevant seven-dimensional multiplication-matrix determinants at 165 distinct arguments modulo 1033 for each mode; it reads neither symbolic value polynomial and uses only the Python standard library.

    set -o pipefail
    python3 -B certify_diagonal.py | diff -u expected.txt -
    python3 -B audit_diagonal.py | diff -u audit.expected.txt -
