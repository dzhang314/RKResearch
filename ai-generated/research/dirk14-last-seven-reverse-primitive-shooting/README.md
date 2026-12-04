# Three terminal conditions from just the last seven sites

This gives a direct way to construct terminal stage data for the [twenty-stage rank-fifteen DIRK chart](../dirk14-terminal-compatible-quadratic-three-control-chart/README.md). The previous criterion solved a fifteen-coordinate and an eight-coordinate system on a full tableau. The same three conditions depend only on seven terminal abscissae and two values at each site. With seven marked terminal stages, their inverse problem reduces to a real cubic and a rational function. We construct three such terminal configurations exactly. None satisfies the *old* global marked equations; new twenty-stage coefficients, or an improved Runge–Kutta stage bound, do not follow.

## Why only seven sites

Use \(y_i=1-c_i\), the inlet's fifth-order discrepancy \(f\), and \(H_i=r_i/b_i\) at a stage of nonzero weight, where \(r\) is the residual row \(d_2\) in the preceding packet. For the linear arguments any nonzero common normalization of \(H\) gives the same condition. All final eight stages of the reference chart have individually nonzero weights; their abscissae are pairwise distinct. Let \(\mathcal I p(x)=\int_0^x p(t)\,dt\).

The true eighth-order stage span restricted to the eighteen weighted rows has dimension thirteen: the full dimension is fifteen, and the old discrepancies \(h,h^2\), independent on the two zero-weight rows, remove exactly two coordinates. With respect to the weighted pairing its annihilator contains
\[
                    f,\quad yf,\quad H,\quad yH,\quad y^2H .
 \tag{1}
\]
These vanishings are precisely the once-marked and \(r\)-moments of the preceding construction. The five columns in (1) are already independent on the last five sites in every ordering tested here, so they form the whole annihilator. Any vector in the restricted trace lifts with both earlier zero-weight entries set to zero by \(h,h^2\).

For an input \(\mathbf v\) in this trace, put \(u_i=b_iv_i,\ z_i=b_i(A\mathbf v)_i\). On an input supported on a terminal suffix, a causal output must have the same support restriction. The eight paid responses from the preceding theorem are
\[
 \sum_i y_i^k z_i=\sum_i(\mathcal I x^k)(y_i)u_i\quad(0\le k\le4),
 \qquad
 \sum_i f_i z_i=\sum_i H_i z_i=\sum_i y_iH_i z_i=0 .
 \tag{2}
\]
Indeed, \(d_2,d_3,rA\) vanish on the input trace; the three additional restrictions are \(d_4,\ell A,rYA\) there. Thus a necessary terminal condition is that if a quartic \(p\) agrees on a suffix with a linear combination of \(f,H,yH\), then \(\mathcal I p\) must agree on that suffix with a linear combination of (1). This is also sufficient for solvability of (2) on that suffix by finite-dimensional duality. The following form proves sufficiency for all three forbidden coefficients at once.

On the **last five** abscissae interpolate the three columns \(f,H,yH\) by quartics \(P_1,P_2,P_3\). On the same five sites write the values of \(\mathcal I P_j\) uniquely as a linear combination \(J_j\) of (1). At a preceding site define the three-component differences
\[
 U_i\coloneqq(f_i,H_i,y_iH_i)-(P_j(y_i))_{j=1}^3,\qquad
 V_i\coloneqq((\mathcal I P_j)(y_i)-J_j(i))_{j=1}^3 .
 \tag{3}
\]
\(U,V\) are both zero at the last five sites. For the cardinal input taking value one at stage \(j=14\) or \(15\), and zero at all other stages among the first fifteen, apply (2) to \(P_1,P_2,P_3\). Subtract the zero sums of \(f,H,yH\) on the output and of each \(J_j\) on the input. The resulting **literal three-vector identity** is
\[
 \sum_{i=13}^{15}z_iU_i=-b_j V_j .
 \tag{4}
\]
The three \(U_i\) form a basis: subtract the three quartic interpolants from the three marked rows in the invertible eight-receiver matrix of the preceding packet, and restrict to the first three columns. Consequently the forbidden entries at \((13,15),(14,15)\) and then \((13,14)\) vanish if and only if
\[
             V_{15}\in\operatorname{span}(U_{15}),\qquad
             V_{14}\in\operatorname{span}(U_{14},U_{15}).
 \tag{5}
\]
No stage before 14 occurs in (5). It has exactly the same proportionality-then-plane form as the first two new forward-stage conditions. For the two cardinal inputs, (4) divided by the individual receiver weights returns the actual forbidden entries, not just three new functions with allegedly similar zero sets. The replay checks these equalities against 180 independently computed coefficients, for all 60 distinct suffix orderings with the terminal three nonendpoint sites fixed. Interchanging the first two nontested sites leaves the last eight data unchanged. The five-selector determinant magnitudes are \(>4.225\,10^{-27}\), the three-vector determinants \(>1.310\,10^{-15}\) in the stated physical normalization. These divisions must be checked before using this criterion in a different or confluent chart.

## Construct the sixth and seventh sites from the end

Assume the final five sites are all marked. Write \(x=y\) now. Their rough-site law from the preceding packet has the form
\[
 H(x)=K(x)-a f(x),\qquad K(x)= (T_\theta/M)(1-x),\qquad a=K(0)/f(0),
 \tag{6}
\]
using \(r\) before its common normalization. Retain this law also on two new marked sites. \(K\) is quartic, so \(P_2+aP_1=K\) as polynomials. If both reverse conditions (5) hold, the primitive of \(K\) must lie in the five-column span (1) on both added sites: it already lies in that span on the last five, and \(K\) itself agrees with \(H+af\) throughout. Conversely, imposing just this primitive relation makes one component in each test redundant.

On the original last five write \(\mathcal I K=A f+B H\) with \(\deg A\le1,\deg B\le2\); this is the same nonsingular five-selector solve. In particular \(A(0)=0\). If \(D=A-aB\) is nonzero at a proposed new abscissa, both marks are now forced to equal
\[
 D\coloneqq A-aB,\quad
 N\coloneqq\mathcal I K-BK,\quad
 M_H\coloneqq AK-a\mathcal I K,\qquad
             f=N/D,\quad H=M_H/D .
 \tag{7}
\]
The degree bounds are \(2,6,5\), respectively. A zero of \(D\) is not divided away in an unrestricted claim: the inverse chart here expressly excludes such points.

Let \(B_5(x)\) be the monic product of the five retained node factors. Continue to denote the quartic matching \(f\) by \(P_1\), and that matching \(xH\) by \(P_3\). For \(j=1,3\), write \(\mathcal I P_j=A_j f+B_j H\) on these five sites. Then the two possibly independent components of the input differences, with their common factors removed, are
\[
 C_1=(N-P_1D)/B_5,\qquad
 C_3=(xM_H-P_3D)/B_5 .
 \tag{8}
\]
Both are linear. The corresponding output polynomials
\[
 E_j=(D\,\mathcal I P_j-A_jN-B_jM_H)/B_5\quad (j=1,3)
 \tag{9}
\]
are of degree at most two. The divisions in (8)–(9) are exact because every numerator vanishes at five distinct sites; the degree bounds follow before any numerical approximation. At a new site the missing component in (3) is \(-a\) times its first component by (6)–(7). Hence the sixth site from the end is obtained from
\[
                       C_1 E_3-C_3 E_1=0 .
 \tag{10}
\]
This is at most a cubic. When the coefficient vectors of \(C_1,C_3\) are independent, they have no simultaneous zero and their evaluation vectors at any two distinct points are independent. Thus **any** further distinct seventh site with \(D B_5\ne0\), given the two marks (7), meets the plane condition: its \(V\) lies in the same two-dimensional plane as the two independent \(U\)'s. This is a constructive inverse statement, not a count of presumed free parameters.

For the last five physical sites in the default chronology of the preceding packet the determinant of the coefficients of \(C_1,C_3\) lies in \((2.368,2.369)10^{14}\). The cubic has one sign-changing real root in each of
\[
 (.01000970,.01000972),\quad (.10371815,.10371818),\quad
 (.48505140,.48505144)
\]
in the \(y\)-coordinate. These three disjoint intervals exhaust the roots and establish their simplicity. All denominators are nonzero. For each root the replay also assigns \(y_{14}=.36\) and checks both original vector conditions (5) at the seven reconstructed sites. The resulting sixth-site values of \(f^2+Sf-\kappa T_\theta\) lie in \((-9.44,-9.42)10^{-6},(3.62,3.64)10^{-5},(5.22,5.24)10^{-5}\); they do not satisfy \(F-Lf=0\) either. Thus the last-seven constructions satisfy the genuine local order-thirteen compatibility subsystem and the fixed rough law, **not** the original full marked quadrature. They identify what must match in a changed global inlet.

## The two order-independent global matching equations

There is also a way to impose the common primitive condition without solving for either new root separately. If **all seven** terminal stages are marked, they are the complementary seven roots of \(G\) after the five old and first two new marked abscissae. Let \(Q_6(y)\) be the monic polynomial whose roots are the six nonendpoint terminal \(y\)'s. Then \(yQ_6\) can be computed by polynomial division of \(G(1-y)\) by the seven fixed initial root factors and normalization. Write \(\widetilde L(y)=L(1-y), \widetilde F(y)=F(1-y)\), and \(H_0=(\widetilde L K-a\widetilde F)/y\); this is a polynomial because the endpoint mark is \(K(0)/a\). Equation (7) on all seven is equivalent to
\[
 \operatorname{rem}_{Q_6}(\widetilde L\,\mathcal I K/y)
 \ \in\ \operatorname{span}\operatorname{rem}_{Q_6}
       \{\,\widetilde F,\ H_0,\ yH_0,\ y^2 H_0\,\}.
 \tag{11}
\]
The division by \(y\) uses the endpoint identity, including \(A(0)=0\). At a regular four-by-four minor, this leaves *two* scalar equations in the six-dimensional remainder space, independent of the order of all seven final marked stages. On the old geometry the degree-2 through degree-5 minor has determinant in \((5.014,5.015)10^{20}\). Solving it leaves two nonzero normalized remainders in \((.5578,.5580),(-2.960,-2.959)\), with normalization by the leading coefficient of \(L\) to remove scale. Condition (11) and the residual cubic (10) provide direct constraints for a search on the actual moving inlet. The packet does not assert that such a match has been found.

Run replay.py with Python, python-flint and SymPy. All constants are reconstructed from the pinned prior packet. The restrictions above (eighth trace, five independent dual columns, regular suffix minors, pairwise distinct abscissae, and the rough law for the inverse specialization) are used explicitly; they do not amount to a classification of arbitrary twenty-stage DIRK methods.
