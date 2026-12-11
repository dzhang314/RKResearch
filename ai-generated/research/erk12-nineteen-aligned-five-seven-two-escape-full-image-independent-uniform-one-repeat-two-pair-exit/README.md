# Uniform independent marker, one repeated inlet and two complete middle pairs

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with uniform square \(v^2=vR(c)\), \(\deg R\le3\). Suppose one inlet is fresh and the other is repeated, and there are **two complete equal-clock pairs within the five middle sites**. Orient the fresh inlet forward. The proof below excludes this entire subchart, without a middle-pairing nonsingularity assumption. One-repeat with zero middle pairs was excluded earlier; exactly one remains. Both-repeat and mixed nonzero pools are separate. The unrestricted real ERK12 interval remains **19--20**. Exact arithmetic, not native Lean.

## 1. All inactive labels paired: a six-dimensional polynomial span

Use the [uniform Cauchy and hull theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-hull-and-hidden-endpoint/README.md). There are ten active \(v\)-sites at distinct active labels, and five nondirty nonendpoint inactive sites at distinct labels, every active site satisfying \(v=R(c)\ne0\). The initial paired clocks are \(p=2t,q=1-2u\), with first reflected half \(r=1-u\) and repeated reflected harmonic label \(c=1-u w\). The three early inactive sites are at \(p,q,c\); the two complete middle pairs each use one of the two remaining inactive sites. Thus every inactive label has an active peer: the monic inactive hull \(H_5\) divides the active hull \(H_{10}\).

With \(R(t)=t^3,\ R(p)=-4t^3,\ k=R(r)\ne0,\ R(q)=-4k\), set \(F=X^2(p-X)\). The three genuine fresh harmonic labels are exactly the three distinct roots of \(R-F\), a cubic with nonzero leading coefficient \(a_f\) since it vanishes at those labels but is nonzero at \(p\). These three labels have no inactive peer, because all five inactive sites are already used in the three early pairs and two middle pairs. Likewise the reflected half \(r\) has no inactive peer; its other two early active labels \(q,c\) are paired. There is one final singleton active middle label \(\nu\). Hence the active-only hull, of degree five, is exactly
\[
H_{10}/H_5=\frac{(R-F)(X-r)(X-\nu)}{a_f}.
\]

The true uniform Cauchy identity, with nonzero residue constants \(\tau,\sigma\), is
\[
R\mathcal B=\frac{\tau}{H_{10}}+\frac{\sigma}{D H_5}
=\frac{\tau D+\sigma H_{10}/H_5}{D H_{10}},\qquad D=D_5 .
\]
The denominator in the last expression has degree 15 and is coprime to \(R\). The exact ordinary moments give \(\mathcal B=O(X^{-13})\), so the numerator is divisible by \(R\) and has degree at most \(\deg R+2\). Thus its quotient by \(R\) has degree at most two, allowing lower-degree \(R\) as well.

Substitute the active-only hull, multiply by \(a_f/\sigma\ne0\), and expand \(R-F\). It follows that
\[
\boxed{F(X)(X-r)(X-\nu)\in R P_2+\mathbb R D.}
\]
Accordingly, with \(L=F(X)(X-r)\), the six polynomials
\[
R,\ XR,\ X^2R,\ D,\ L,\ XL
\]
of degree at most five are linearly dependent. This is a necessary six-by-six determinant condition in \(P_5\), independent of the unknown singleton clock \(\nu\). No generic-degree assumptions or numerical middle entries are needed.

## 2. Necessary integer gates and guard divisions

As in the [uniform one-repeat no-pair packet](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-one-repeat-no-pair-exit/README.md), the four initial active labels \(t,p,r,q\) are pairwise distinct and the nonzero half scales \(t,u\) give the integer Vandermonde-scaled interpolation numerator \(\mathscr R=\Delta R\) from the four reads above. The true fresh derivative marker polynomial is \(E_f\), the actual repeated harmonic equality is \(G=\mathscr R(1-u w)-\Delta k w^2(2-w)\), and the actual repeated marker polynomial \(R_r\) is obtained by dividing \(16D(u w)-w^3(3w^2-15w+20)D(2u)\) by \(w-2\). Here \(w\ne0,1,2\).

Strip the earned factors \(t^7\) from \(E_f\) and \(tu(w-1)\) from \(G\), and their integer contents, to obtain \(E_{f0},G_0\). Their multidegrees in \(t,u,k,w\) are \((10,10,2,0),(5,5,1,2)\). With
\[
\mathcal C=(t+u-1)(t+2u-1)(2t+u-1)(2t+2u-1),
\]
define the exact primitive quotient
\[
S_0=\operatorname{pp}\frac{\operatorname{Res}_k(E_{f0},G_0)}
 {tu^2\mathcal C^2},
\]
of multidegree \((9,8,0,4)\). All these factors are nonzero in the original chart; the four factors of \(\mathcal C\) are the cross differences of the four distinct initial active labels. The actual \(w\) is a common root of \(R_r,S_0\).

Replace the three \(R\)-columns of the six-by-six span matrix by \(\mathscr R\)-columns, since \(\Delta\ne0\). Its integer determinant \(J(t,u,k)\) has multidegree \((19,17,3)\). Divide its earned nonzero factor
\[
t^5u(t+u-1)(t+2u-1)(2t+2u-1)
\]
and remove integer content, obtaining \(J_0\) of multidegree \((11,13,3)\). Both \(J_0\) and \(E_{f0}\) vanish at the actual \(k\).

Form \(U=\operatorname{Res}_k(E_{f0},J_0)\) and \(V=\operatorname{Res}_w(R_r,S_0)\), of bidegrees \((46,44),(36,40)\). In \(U\) divide the earned nonzero factor \(t^3u^4\mathcal C^4(2t+u-1)^2\). Its remaining polynomial is, up to integer content, \(H_{13}H_{23}^2H_{20}\), with
\[
\begin{aligned}
H_{13}&=24tu^2-36tu+15t+24u^3-48u^2+36u-10,\\
H_{23}&=12t^2u-10t^2+24tu^2-36tu+15t+12u^3-24u^2+18u-5 .
\end{aligned}
\]
The exact primitive residual \(H_{20}\) has bidegree \((20,13)\). The subscripts here only distinguish three polynomial factors; their exact bidegrees are \((1,3),(2,3),(20,13)\). We do **not** discard either small factor as a guard. Thus one of these three factors and the primitive \(V\) must vanish.

## 3. All finite characteristic-zero factor strata

The exact integer resultants in \(u\) of each of the three factors with primitive \(V\) have respective degrees and factor-degree lists
\[
124:20+104,\qquad
160:38+122,\qquad
1168:4+454+710.
\]
The replay checks exact factor products and all multiplicities are one. Necessary resultant vanishing is valid even for an actual eliminated-degree drop.

The degree-four factor is handled in its exact quotient algebra. The univariate \(u\)-gcd of the corresponding \(H_{20}\) and \(V\) is linear, and its squarefree radical divides the nonzero early guard \(tu\mathcal C D(2t)D(2u)\). These last two factors are nonzero because both first-paired markers are genuinely independent and nonfixed. Thus this entire small stratum is excluded, without attempting to assume \(D'\ne0\).

The six other factors are irreducible over \(\mathbb Q\), verified by full-degree squarefree residue partitions and their Rabin tests, intersecting possible characteristic-zero factor degrees to \(\{0,\deg\}\). Each is rejected by the following specified simple-root good places:

| degree | prime | \(t\) | \(u\) | \(w\) | \(k\) | contradiction |
|---:|---:|---:|---:|---:|---:|---|
|20|17|5|1|1|0|inactive matrix rank four|
|104|13|9|7|7|3|inactive matrix rank four|
|454|13|9|7|7|3|inactive matrix rank four|
|710|13|10|3|6|none|original integral \(k\)-gcd one|
|122|31|23|3|21|none|original integral \(k\)-gcd one|
|38|41|8|25|38|infinity|projectively scaled inactive matrix rank four|

For every row \(t\) is a simple root of the full-degree irreducible polynomial at that prime. The corresponding \(H\) and \(V\) have their full degrees in \(u\) and common gcd \(u-u_0\), as checked explicitly. Thus any actual \(u\) is algebraic and integral at a place extending that one, with the specified unique residue. The original repeat polynomial \(R_r\) retains degree four and its common gcd with \(S_0\) is \(w-w_0\). Hence the same argument makes the actual \(w\) integral with its unique specified residue.

For degrees 20,104,454, \(E_{f0}\) retains degree two in \(k\) and the three original equations \(E_{f0},G_0,J_0\) have common gcd \(k-k_0\). This makes the actual \(k\) integral and gives its forced residue. The inactive hull includes the three distinct original paired labels \(p,q,c=1-u w\); write \(H_5=J_3 Q_2\), \(J_3=(X-p)(X-q)(X-c)\), \(Q_2\) monic. The true weighted inactive identity requires \(R H_5\equiv-\sigma K\pmod D\), where \(K=42X^2(1-X)^2D'\) and \(\sigma\ne0\). Hence the coefficient matrix modulo \(D\) of
\[
\mathscr R J_3,\quad X\mathscr R J_3,\quad X^2\mathscr R J_3,\quad K
\]
must have rank at most three, regardless of unknown \(Q_2,\sigma\) integrality. On each of these three specified residues its rank is exactly four, contradicting the characteristic-zero minor identities. A reduction such as \(k_0=0\) or \(w_0=1\) is not itself used to exclude an actual field element; only the polynomial rank obstruction is.

For degree 710 the original \(E_{f0}\) retains degree two; for degree 122 the original \(G_0\) retains degree one, so \(k\) is integral in either case. The original three-polynomial \(k\)-gcd in each residue field is one. This excludes both fields directly.

The degree-38 stratum needs special care. In its residue field all three original \(k\)-polynomials lose their formal leading coefficients: their degrees are 1,0,2 rather than 2,1,3, and their gcd is one. Thus no integral \(k\) can occur, but one must **not** conclude that \(k\) is integral. The original equations are nonzero in characteristic zero because their reductions are nonzero, so any actual \(k\) is algebraic. Extend the place to it. If a solution existed it would have negative valuation, so \(k^{-1}\) is integral with zero residue. Since \(\mathscr R\) is affine in \(k\), the scaled polynomial \(\mathscr R/k\) is integral and reduces to the coefficient of \(k\) in the original numerator, namely \([0,10,34,2]\) modulo 41. The necessary inactive matrix rank condition is homogeneous in its first three columns, hence holds equally with \(\mathscr R/k\). At this projective infinity value the matrix of those three columns and \(K\) reduces to
\[
\begin{pmatrix}
13&38&28&40\\
37&32&11&4\\
1&5&30&28\\
12&40&10&18\\
14&6&14&32
\end{pmatrix},
\]
of rank four. Thus the nonintegral \(k\) alternative is excluded as well. This addresses exactly the otherwise unearned leading-coefficient/integrality loophole.

The residue divisions in the matrix ranks all use a unit leading divisor of \(D\). No actual unknown hull coefficient is assumed integral; rank four in reduction directly contradicts characteristic-zero zero minors. All finite-field checks are performed only on specified irreducible fields and their forced integral/projective reductions.

This proves the complete two-middle-pair one-repeat exclusion. The sole possible one-repeat count left is exactly one complete middle pair.

## Replay

The exact FLINT cold replay verifies the six-by-six determinant, every guard quotient and all three integer resultants, the small exact field guard, six irreducibility certificates, forced good-place clock roots, and ordinary/projective inactive matrix obstructions. Read-only Dot cloud cold runtime 1m6.620s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
