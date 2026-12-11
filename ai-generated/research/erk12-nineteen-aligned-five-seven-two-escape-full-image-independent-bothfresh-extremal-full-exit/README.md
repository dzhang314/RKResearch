# The full ordinary-image aligned ERK12 two-escape chart is impossible

**Theorem.** There is no real strict nineteen-stage ordinary order-twelve tableau in the aligned full-spread \((f_5,f_6)=(5,7)\), two-escape **single-clock** core chart with full ordinary image in the sense of the [reflected transpose theorem](../erk-weighted-reflected-transpose-order-criterion/README.md) (\(\lambda\alpha\mu\ne0\)).

The new proof excludes two genuine fresh inlets with both extremal middle pairs, without a pool hypothesis or any assumption that the two half scales or normalized pair clocks are equal or unequal. Section 5 combines this with the earlier exclusions. Incomplete ordinary images, multiclock second adjoints, and tableaux outside the named alignment, rank, full-spread and two-escape flags are not covered. The unrestricted real ERK12 interval remains **19–20**. Written proof and exact finite-field certificate with characteristic-zero transfer; not native Lean.

## 1. Reduce an actual tableau to a finite unit fiber

Use the [actual supported rows and hull equations](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-extremal-equal-half-exit/README.md). Put \(a=\lambda_M/t,\ b=\nu_M/u\), where \(\lambda_M,\nu_M\) are the two local pair clocks and \(t,u\) their respective nonzero half scales. Both supported rows have the same explicit polynomial shape \(\eta\). The anchored pairing \(B_J\) is symmetric. Let \(L\) be the primitive integer polynomial proportional to \(\eta(t,a)B_J^{-1}\eta(u,b)^{\mathsf T}\); let \(F=\partial_t L,\ G=\partial_u L\), with the normalized pair clocks held fixed. The necessary equations are
\[
 U(t,a)=U(u,b)=0,\qquad L=F=G=0.
\]
Here \(U\) is the explicit primitive hull-advance polynomial from the supported row theorem. The cross equations are obtained from the ordinary, once-advanced and marked pairings of the disjoint genuine supported models.

By the [19-adic unit theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-extremal-units-at-19/README.md), \(t,u,a,b\) are valuation units at every extension of the rational 19-adic valuation to the coefficient field. At least one such extension exists: use the Gauss valuation on a transcendence basis and then extend it to the algebraic part. No algebraicity assumption on the four characteristic-zero parameters is needed. Specialize all four **at this one place** and work over an algebraic closure of its residue field. In the remaining proof the same symbols denote the nonzero finite residues. The equations still hold. The computations below over \(\mathbb F_{19}\) give polynomial identities, so the original residue field need not be finite.

## 2. The cross Dixon determinant

For \(P_1=L,\ P_2=F,\ P_3=G\), form the determinant of the rows \((P_i(a,b))_i,(P_i(c,b))_i,(P_i(c,d))_i\), where \(c,d\) are new indeterminates and \(t,u\) are unchanged. The determinant is divisible by \((a-c)(b-d)\). Exact division gives a quotient of degrees \((10,10,2,5,5,2)\) in \((t,u,a,b,c,d)\). If the three cross polynomials vanish at \(a,b\), the determinant vanishes identically in \(c,d\). The divisor still specializes to a nonzero polynomial in \(c,d\), so the quotient also vanishes identically. The nonzero row of 18 monomials \(a^ib^j\), \(0\le i\le2,\ 0\le j\le5\), therefore annihilates the coefficient matrix on \(c^kd^\ell\), \(0\le k\le5,\ 0\le\ell\le2\). Its determinant \(D(t,u)\) must vanish, even at dropped leading coefficients.

The exact Bareiss determinant has bidegree \((117,117)\) and factors, up to a nonzero field scalar, as
\[
 D(t,u)=t^9u^9D_{84}(t,u)\prod_{i=1}^4 V_i(t)^2 V_i(u)^2.
\]
Here \(D_{84}\) has bidegree \((84,84)\) and the four monic irreducible axis factors are
\[
\begin{split}
V_1(X)&=X^2+6X+14,\qquad V_2(X)=X^3+6X^2+6X+9,\\
V_3(X)&=X^3+6X^2+17X+2,\qquad V_4(X)=X^4+9X^3+10X^2+2X+10.
\end{split}
\]
Only this product and the bidegree of \(D_{84}\) are needed, not its irreducibility.

At a root \(t\) of an axis factor the specialized left curve \(U(t,a)\) is not identically zero. Its exact factorization gives one representative per nonzero \(a\)-orbit in an extension field. The degrees of these fields over \(\mathbb F_{19}\) are \(2,4,14;\ 3,27;\ 3,9,18;\ 4,8,28\), respectively for the four axis factors. For each representative the actual ordinary and two marked cross rows and \(U(u,b)\) give four polynomials in \(u,b\). Their six pairwise formal \(b\)-resultants have a nonzero common gcd supported only at \(u=0\). The small-resultant interpolation uses the Sylvester degree bounds and distinct evaluation nodes in the corresponding field. This excludes each \(t\)-axis factor because \(u\) is a unit. The original system is invariant under \((t,u,a,b)\mapsto(u,t,b,a)\), which exchanges \(F,G\), so the same excludes the axis factors at \(u\). The monomial factors cannot vanish. Thus \(D_{84}(t,u)=0\).

## 3. Two verified projections leave one scale residue

The polynomial
\[
 Q(t,u)=\operatorname{Res}_a\left(
       \frac{\operatorname{Res}_b(L,F)}{u^3a^3},\, U(t,a)\right)
\]
has bidegree \((240,120)\). The division is exact, and \(u,a\) are units so it loses no solution. Thus \(Q(t,u)=0\); swapping the two ends gives \(Q(u,t)=0\). Both formal resultants
\[
 T_0(t)=\operatorname{Res}_u(D_{84}(t,u),Q(t,u)),\qquad
 T_1(t)=\operatorname{Res}_u(D_{84}(t,u),Q(u,t))
\]
must vanish. For formal \(u\)-degrees \(m,n\) and coefficient degree bounds \(d_1,d_2\) in \(t\), the Sylvester determinant has \(t\)-degree at most \(nd_1+md_2\), from its \(n\) rows of the first polynomial and \(m\) rows of the second. The two bounds here are \(120\cdot84+84\cdot240=30240\) and \(240\cdot84+84\cdot120=30240\).

The replay computes the resultants modulo 7,561 distinct irreducible monic quartics. It checks irreducibility of each quartic \(h\) by \(X^{19^4}\equiv X\pmod h\) and \(\gcd(X^{19^2}-X,h)=1\). In each quotient field the Euclidean product formula is used at the formal Sylvester degrees. A degree drop restores a power of the other leading coefficient and, for a drop in the first input, the sign \((-1)^{n\,\text{drop}}\). If both leading degrees drop, the formal resultant is zero (a common root at infinity). Thus degree loss during specialization is not discarded.

The coprime product of all quartics has degree 30,244, greater than the degree bound for both projections. The CRT reconstruction verifies every congruence. Its two polynomials must therefore equal the true resultants. Their degrees are 30,060 and 30,240, and their common monic gcd is \(t+5\). Thus \(t=14\) in residue. Applying the same argument to the swapped original system proves \(u=14\). This asserts neither equality in characteristic zero nor symmetry of the chosen Dixon matrix.

## 4. Exact checks in the two residual fields

The actual \(U(14,a)\) has degree nine and two simple irreducible factors of degrees one and eight. The degree drop does not omit a possible \(a\), which is finite at the common place. At a representative of each orbit, \(U(14,b)\) and the three original cross polynomials specialized at \(t=u=14\) have gcd one in \(b\). These are checks on the full original \(b\)-equations over the corresponding exact fields, not only at their base-field roots. Frobenius conjugation gives the same conclusion at every other \(a\)-root. Gcd one remains so under further field extension. The unit system has no solution, contradicting the assumed real tableau.

## 5. Dispatcher for the full ordinary image

The [endpoint-marker dichotomy](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-uniform-exit/README.md) separates a lower marker in the preceding span from an independent fifth marker. The lower marker is excluded by the [completed harmonic middle-block theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-harmonic-middle-block-complete/README.md) together with its earlier constant and three-peer cases. For an independent fifth marker, the disjoint pool branches are:

| Independent-marker branch | Exclusion |
| --- | --- |
| Uniform square \(Q_1=0\) | [Complete uniform dispatcher](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-complete-exit/README.md) |
| \(Q_1\ne0\) and every \(Bv\)-pool zero | [Complete zero-pool dispatcher](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-complete-causal-tail-exit/README.md) |
| \(Q_1\ne0\), some \(Bv\)-pool nonzero; \(L_{\rm labels}=13\) | [Causal pairing and clock count](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-L13-exit-and-L12-hulls/README.md) |
| Same mixed branch, \(L_{\rm labels}=12\) | [Both-fresh sole pair](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-sole-pair-complete-exit/README.md), [one-repeat no pair](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-no-pair-complete-exit/README.md); two repeats exceed the double-label budget |
| Same mixed branch, \(L_{\rm labels}=10,11\), two repeats | [No extremal pair](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-both-repeat-no-extremal-pair-exit/README.md) and [repeat end pair](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-repeated-end-first-pair-exit/README.md) |
| Same mixed branch, \(L_{\rm labels}=10,11\), one repeat | [No pair](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-no-pair-complete-exit/README.md), [rank three](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-rank-three-complete-exit/README.md), and rank four [repeat end extremal](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-one-repeat-rank-four-repeated-extremal-exit/README.md) or [shifted repeat end](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-one-repeat-shifted-repeat-exit/README.md) |
| Same mixed branch, \(L_{\rm labels}=10,11\), both fresh | [One pair](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-sole-pair-complete-exit/README.md), [rank three and shifted rank four](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-rank-three-and-shifted-four-exit/README.md), and both extremal pairs by §§1–4 |

Here \(L_{\rm labels}\) counts distinct numerical clocks at the fifteen nondirty nonliteral-endpoint positions. The [Cauchy census](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md) gives \(10\le L_{\rm labels}\le13\) in the mixed branch; that bound is not assumed in the uniform or zero-pool branches. The [genuine inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md) makes each end either fresh or repeated. Thus both the lower-marker and independent-marker alternatives are excluded for the full ordinary image. Incomplete-image single-clock core cases (localized and nonlocalized), multiclock core cases and other rank or alignment geometries still require separate arguments.

## Replay

Combined cold replay: 61.932 seconds, exit zero. Python and python-flint required. Verify the pinned prerequisites and run:

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
