# Ten coprime clocks: exact scalar family and two causal filters

In the [adjacent two-invisible cyclic chart](../ERK10-ADJACENT-INVISIBLE-KRYLOV-TERMINAL.md), assume all ten available middle live stages (physical 4 through 13) have distinct \(p\)-active clocks and \(\gcd(Q,H)=1\). We work over a characteristic-zero field. The setting is the actual strict 14-stage, rooted-order-ten equality candidate, with only 2 and 3 unweighted and their quadratic defects nonzero at distinct clocks. In the scalar converse below no tableau or order sufficiency is asserted.

Write \(L=42X^4-84X^3+56X^2-14X+1,\ H=XL\). Rescale the genuine pure generator \(p\) so its terminal factor \(Q\) is monic, with \(d=\deg Q\le2\). Denote the middle clocks by \(x_i=c_i\) and let \(D=\prod_{i=4}^{13}(X-x_i)\). They avoid all roots of both \(Q,H\). Indeed \(Qp=H\) on these rows, \(p_i\ne0\), and \(Q,H\) are coprime. In particular they never equal the old origin. **One middle row may have clock 1**; the old terminal is a separate physical coordinate, not a factor in \(D\).

**Results.** The scalar system is equivalent to a monic sextic, monic \(Q\) and one nonzero scalar, with the explicit guards below. For fixed real clocks it leaves at most eight weight/profile fits and no continuous freedom. These scalar conditions are not enough: the actual forward flag makes each of physical clocks **7, 8 and 9** unique given the preceding middle clocks, if a continuation exists. The genuine live reverse allows at most **3, 2 and 2** choices for physical **11, 10 and 9**, successively given the preceding reversed middle clocks and the fitted \(Q\). An exact ten-real-clock scalar control has a three-clock opening with **no** continuation. No part of this proof claims that the whole ten-label case is empty, or changes the unrestricted ERK10 interval.

## 1. Forward and converse for the pooled scalar system

With monic \(Q\), all scalar data on this chart have the form
\[
 \begin{split}
 D&\equiv -30\lambda (1-X)^2 H'(X)Q(X)^2\pmod {L(X)},\\
 p_i&=H(x_i)/Q(x_i),\quad
 b_i=\frac{\lambda Q(x_i)^2}{H(x_i)D'(x_i)}\quad(4\le i\le13),\\
 b_1&=\frac1{30}+\frac{\lambda Q(0)^2}{D(0)},\qquad b_{14}=\frac1{30}.
 \end{split}                                                     \tag{1}
\]
In particular \(b_1\ne1/30\). The free parametrization is
\(D=(L/42)E+\operatorname{rem}_L[-30\lambda(1-X)^2H'Q^2]\)
with \(E\) monic of degree six, \(Q\) monic of fixed degree \(d\), and \(\lambda\ne0\): \(7+d\) scalar coefficients before open or splitting guards and the discrete placement of the roots. Require \(\gcd(Q,H)=1\), \(D\) split over the coefficient field into ten distinct roots avoiding \(HQ\), and the displayed \(b_1\ne0\). A genuine physical ordering also requires \(c_{13}\ne1\) by the original shifted-order-nine floor.

**Necessity.** The previous cyclic chart writes the pooled \(bp,bp^2\) masses as \(P(x_i)/D'(x_i), M(x_i)/D'(x_i)\), with \(QM=HP\). If \(d=2\) it gives \(\deg P\le2\); if \(d\le1\) it gives \(\deg P\le d\). Nonzero pooling and coprimality force \(P=\lambda Q\). This proves the two middle formulas.

For a scalar polynomial \(f\) of degree at most nine, take residues of \(Q^2 f/(H D)\), or use elementary Lagrange interpolation at the fifteen distinct roots of \(H D\). Its numerator has degree at most thirteen, so
\[
 \sum_i \frac{Q(x_i)^2 f(x_i)}{H(x_i)D'(x_i)}
 =-\sum_{H(a)=0}\frac{Q(a)^2 f(a)}{H'(a)D(a)}.                 \tag{2}
\]
One can apply this in the splitting field. The six-point Lobatto rule at the five roots of \(H\) and 1 has degree-nine exactness: dividing by \(X(1-X)L\) leaves a cubic multiplier whose four required moments vanish by integrating the displayed \(L\). Its endpoint masses are \(1/30\). At an interior root \(a\) its mass is \(1/[30(1-a)^2H'(a)^2]\), by applying the [cardinal mass identity](../erk10-adjacent-invisible-root-fibres/README.md) to \(H/(X-a)\). Equating the six masses after substituting (2) in the ordinary quadrature proves (1). This argument does not require the middle clocks to avoid 1.

**Converse with explicit scope.** Start with the guarded \(E,Q,\lambda\) and (1), with \(p=0\) at the two endpoints. Equation (2) and the six fixed cardinal masses prove every ordinary degree-zero through degree-nine moment. Since \(b_i p_i=\lambda Q(x_i)/D'(x_i)\), every \(bp\) moment through \(8-d\) vanishes; since \(b_i p_i^2=\lambda H(x_i)/D'(x_i)\), every square moment through three vanishes. The nonterminal scalar relation \(H=Qp\), the terminal values, and nonzero pooling all hold. This is exactly a converse for **these scalar data and tests**. It supplies neither ghost values and incoming taps nor any non-scalar rooted condition.

**Real sites.** Let \(a_1<\cdots<a_4\) be the four interior Lobatto roots. At each, \(Q(a)^2>0\) and \(D(a)\) has sign \(-\mathrm{sgn}(\lambda H'(a))\). Those four signs alternate. Thus each consecutive open gap \((a_j,a_{j+1})\) contains an **odd** number of middle clocks, with no bound on the locations of the remaining clocks. For fixed \(D\) the signs fix the sign of \(\lambda\). At each \(a\),
\[
 (\sqrt{|\lambda|}\,Q(a))^2
       = |D(a)|/[30(1-a)^2 |H'(a)|].
\]
There are at most eight sign vectors up to simultaneous negation. Interpolate each set of four signed square roots, retain only polynomials of the indicated degree, and normalize their leading coefficient to recover \(Q,\lambda\). Equivalently degree at most two requires the signed values divided by \(L'(a)\) to sum to zero. The smaller degree and all guards must still be checked.

## 2. The paid reverse room and a determined tap

The old \(E_5\) contains both ghost axes and the actual terminal indicator. On the eleven nonterminal live rows, \(p=H/Q\) even at 0; the numerical \(E_5\) restriction has numerator space
\[
 Q\mathcal P_{\le5}+H\mathcal P_{\le2}=\mathcal P_{\le7}
\]
over denominator \(Q\). Indeed these spaces lie in degree at most seven, and their intersection is exactly the line \(K QH\) by coprimality and \(\deg H=5\). There are eleven **distinct** nonterminal sites, with hull \(X D(X)\). Put \(\omega_i=Q(c_i)/(XD)'(c_i)\) on them; put it zero on both ghosts and stage 14. Then \(V_3=E_5^\perp=\omega\mathcal P_{\le2}(c)\), by ordinary barycentric interpolation. Clock multiplication sends \(V_2\) into \(V_3\), forcing \(V_2=\omega\mathcal P_{\le1}\) by the known rank two; likewise \(V_1=K\omega\). There is no wraparound of degrees two or three on eleven different sites.

Use the actual weighted transpose of the **live submatrix** in reverse physical order and \(Y=1-C\). Its quadratic defect \(u=A^\vee Y-Y^2/2\) is \(V_1\) divided by the live diagonal weights, up to nonzero scale; it is nonzero at old 13 by the first reverse nonorigin tap. The true right flags give \(W_2=\langle u,Yu\rangle,\ W_3=\langle u,Yu,Y^2u\rangle\), with \(A^\vee W_1\subset W_2,\ A^\vee W_2\subset W_3\). The reflected polynomial primitive errors of degrees two, three and four are in \(W_1,W_2,W_3\) respectively, by the old integration-by-parts tests against \(E_7,E_6,E_5\); the ghost axes are already in \(E_3\). These are **linear** reverse statements: no reverse square closure or full reverse order is invoked.

By (1), on all ten middle rows there is a single scalar \(\sigma\ne0\) with
\[
 u_i=\sigma p_i/c_i=\sigma G(y_i),\quad y_i=1-c_i,\quad
 G(Y)= L(Y)/Q(1-Y).
\]
Here \(L(1-Y)=L(Y)\). At the reverse origin, old 14, use its **actual \(u_{14}=0\)**, not an extrapolation of \(G(0)\). With \(t=1-c_{13}\ne0,\ s=1-c_{12}\), the literal entrance fixes \(\sigma=-t^2/(2G(t))\). Its next quadratic equation now fixes the physical tap
\[
 A_{13,12}={b_{12}\over b_{13}}\,{s^2/2+\sigma G(s)\over t}.
\]
There is no division by \(s\), so an old stage 12 at clock 1 is not dropped.

## 3. Finite, testable forward and reverse chronology

**Forward.** Take \(h(0)=0,\ \deg h\le4,\ \deg\ell\le1\). On live inputs take \(h(c)+p\ell(c)\); use the two true ghost axes to set the ghost coordinates to zero. This is a grade-four vector with model \(h\). Let \(t_1,\dots,t_m\) be the first middle clocks in forward chronology, with \(3\le m\le5\). The linear equations \(h(t_j)+p(t_j)\ell(t_j)=0\) leave dimension at least \(6-m\). Every such vector is zero throughout the old prefix (including the origin) up to those stages. Its advance has model \(Jh\) and on live rows differs from that model by \(p\) times a degree-at-most-two polynomial. Thus, writing \(M\) for the quadratic interpolant to \(Q(t_j)(Jh)(t_j)/(t_j L(t_j))\) at the first **three** middle nodes, the polynomial
\[
       F(X)=Q(X)(Jh)(X)/X-L(X)M(X)
\]
must vanish at **all** the first \(m\) middle clocks and at the next one. Failure at a known clock already rejects the history. There is no pole: \(Jh\) is divisible by \(X^2\). Dividing by \(\prod_{j=1}^m (X-t_j)\) gives residuals of degree at most \(6-m\). The construction is linear and injective on that input nullspace: \(F=0\) implies \(L\mid Jh/X\), since \(Q,L\) are coprime. But \(Jh/X\) has degree at most four and vanishes at 0 while \(L(0)=1\); hence \(h=0\), then \(\ell=0\) at all the distinct active nodes. At least \(6-m\) independent residuals of degree \(\le6-m\) have at most **one** common root (two distinct common roots would leave room for at most \(5-m\) independent polynomials). This gives the stated successive unique-next cuts for old physical 7, 8 and 9.

**Reverse.** Work in \(Y\) and use \(G=L/Q(1-Y)\) at the middle nodes. After the first two reversed middle clocks take the space of \(h(Y)+(u/\sigma)\ell(Y)\) with \(h(0)=0,\ \deg h\le2,\ \ell\) constant. For histories of \(m=3,4\) use \(\deg h\le3,\ \deg\ell\le1\). These actual inputs vanish at the reverse origin by construction. Impose the \(m\) middle zeros \(h(t_j)+G(t_j)\ell(t_j)=0\). The genuine linear reverse rooms of §2 show that their advances differ from \(Jh\) there by \(G\) times an affine or quadratic polynomial, respectively. Hence use the residual numerator
\[
             Q(1-Y)(Jh)(Y)-L(Y)M(Y)
\]
where \(M\) interpolates \(Q(1-t_j)(Jh)(t_j)/L(t_j)\) on the first two or three nodes, respectively. As above it must vanish at all known nodes and the next one. The residuals after the known factors are removed are independent on the input nullspace: a zero identity would require \(L\mid Jh\), impossible for nonzero \(h\) since \(Jh\) has degree at most four and vanishes at zero. Once \(h=0\), there are enough active nodes to force \(\ell=0\). The dimension and degree bounds are:

| Known reverse middle clocks | Independent residuals, at least | Residual degree, at most | Possible next clocks, at most |
|---:|---:|---:|---:|
| 2 | 1 | 3 | 3 |
| 3 | 2 | 3 | 2 |
| 4 | 1 | 2 | 2 |

The reversed middle clocks are distinct from **each other**, even if one is zero and matches the reverse origin's clock with a different stage profile. The argument never fits \(G\) at that physical origin.

## 4. A real control which the causal tests genuinely reject

Set \(Q=1,\lambda=1/10000,\ A_6=(X+3)(X+2)(X+1)(X-2)(X-3)(X-4)\). Take \(D=A_6 B\), with
\[
 B=L/42-30\lambda\,\operatorname{rem}_L[(1-X)^2 H'(X) A_6^{-1}\bmod L].
\]
The [exact replay](replay.py) checks four disjoint sign changes for \(B\), at endpoints \(11,12;\ 35,36;\ 64,65;\ 88,89\), all divided by 100. This gives ten distinct real middle clocks with all guards, and \(b_1=15617370812273/468931868440320\). Independently summing through the degree-ten quotient checks the literal ten ordinary moments, nine first moments, and four square moments.

Assigning physical 4, 5, 6 the values \(-3,-2,-1\) produces three exact residual cubics with gcd 1, so **no** physical stage 7 clock works for that opening. In the separate reversed assignment, reflected middle clocks 4,3 cannot be followed by 2: its cleared low-bank residual is 625351794001. These are genuinely new causal restrictions on a nonempty scalar family, not counterexamples to the existence of a 14-stage method.

The [stock Lean module](../../lean/RKCert/ReviewedNative/ERK10AdjacentCoprimeTenClocks.lean) checks the cleared three-clock secant, a signed four-square gate, and an integral Bézout identity excluding simultaneous roots of the first two forward control cubics. It checks on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The isolated real roots, scalar normal form, graded rooms and finite interpolation cuts are the exact replay/mathematics above, not an end-to-end native order theorem.
