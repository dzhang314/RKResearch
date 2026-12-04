# Four inlet parameters determine at most two complete clean grids

**Theorem.** In the [real nineteen-stage aligned, full-spread ERK12 case with head lengths \((2,3)\)](../erk12-late-surplus-two-three-no-early-clean-terminal/README.md#which-tableau-hypotheses-are-used), fix the four physical inlet parameters
\[
 (t,z,r,x)\coloneqq(c_3,c_6/t,c_8/t,c_{10}/t),\qquad
 K\coloneqq\mathbb Q(t,z,r,x).                                      \tag{1}
\]
There are at most **two** possible complete grids, where a grid records separately the seven distinct early clean abscissae and the four distinct late clean labels, each as an unordered set. In each grid all eleven numbers lie in a tower of at most two quadratic extensions of \(K\). If one early clean abscissa is 1, there is at most **one** such grid: both new early abscissae belong to \(K\), and only the pair at stages 13 and 14 may require a quadratic extension.

The result covers both possibilities for the actual coefficient \(A_{11,10}\). Neither that coefficient nor any other unknown entry is supplied with the four clocks. The conclusions do not order all the stages, give a finite bound for the tableau coefficients, or exclude nineteen stages.

## 1. The original coefficient connecting stages 10 and 11

The five known early clean abscissae are \(0,2t,zt,rt,xt\). Write \(y=c_{11}/t,\ k=c_{12}/t\). By the [clean census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) and [coprimality](../erk12-late-surplus-two-three-coprimality/README.md), both are new and distinct, and the calibrated pole \(\xi\) is not a clean label. The [original eleventh-row equation](../erk12-late-surplus-two-three-finite-eleventh/README.md) provides a nonzero polynomial \(\Upsilon\in K[X]\) of degree at most two with \(\Upsilon(y)=0\). The goal is to decide how much this constrains the *pair* \(\{y,k\}\), not just \(y\).

First suppose **\(A_{11,10}\ne0\)**. Put \(\widehat A=A/t,\ \widehat C=C/t\). From the [original charge construction](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md#2-use-the-fifth-independent-seventh-grade-direction), the grade-five vector \(\mathbf g\) vanishes through 10 and the grade-five \(\mathbf u_E\) vanishes through 9 with \(u_{E,10}=E(x)\ne0\). The commutator expression
\[
       \mathcal R\coloneqq\widehat A^2+\widehat A\widehat C
                                            -\widehat C\widehat A                 \tag{2}
\]
applied to either is pure of grade seven and zero through 10. By the [four independent actual clean probes](../erk12-late-surplus-two-three-four-probe-determinant/README.md), together with the five dirty indicators and the rank-ten upper bound, this subspace has dimension at most one. At 11 the two values are zero for \(\mathcal R\mathbf g\) and
\((x-y)\widehat A_{11,10}E(x)\ne0\) for \(\mathcal R\mathbf u_E\). Hence \(\mathcal R\mathbf g=0\) at **all** stages. At 12 it reads
\[
  0=(y-k)(\widehat A\mathbf g)_{12}
    =(y-k)\widehat A_{12,11}g_{11}.                              \tag{3}
\]
The clocks differ, so the true primitive \(\widehat A\mathbf g\) is zero through 12. The identical clean formula that yielded \(\Upsilon(y)=0\) now gives \(\Upsilon(k)=0\): the removed five inlet factors and the denominator of the marker are nonzero at both new clocks. Thus \(\Upsilon\) has degree exactly two and distinct roots \(y,k\). No coefficient of \(A\) was set to zero in this argument.

If **\(A_{11,10}=0\)**, swap the physical stages 10 and 11. This preserves strict explicitness and all the chart hypotheses and leaves the inlet through 9 unchanged. Each of the two clocks is therefore a genuine tenth-row solution with just those earlier donors, as in the [actual adjacent-swap proof](../erk12-late-surplus-two-three-smooth-twelfth/README.md#how-a-twelfth-clock-can-evade-the-known-quadratic). In particular, with the original tenth-row polynomials,
\[
         A_2(x)=A_2(y)=Z_q(x)=Z_q(y)=0 .                         \tag{4}
\]
The nonzero \(A_2\in K[X]\) has degree at most two, so it must have degree two with two distinct roots, and \(A_2\mid Z_q\). One root is the already known \(x\). Thus \(y\) is its *unique other root in \(K\)*, and it must pass \(\Upsilon(y)=0\). This uses the original rows, not the necessary but weaker statement that the inlet is singular.

## 2. Count the grids, not the tap cases

From \(A_2,Z_q,\Upsilon,x\) alone, try to find a distinct other root \(y_0\) of the quadratic \(A_2\), requiring \(Z_q(y_0)=\Upsilon(y_0)=0\). Require also that \(t y_0\) be distinct from the five known clean clocks and the pole. If the quadratic, root, or guards fail, the zero-coefficient case is impossible. In every remaining realization \(\{y,k\}\) is the pair of distinct roots of \(\Upsilon\). Their quadratic hull is defined over \(K\), so the unordered early grid is uniquely known without choosing an ordering. Its monic hull \(H_7\) is in \(K[X]\). The primary polynomial \(P\), the interpolant of \(F/(X-\xi)\) at its roots, is therefore defined over \(K\): explicitly \(P\) is the remainder modulo \(H_7\) of \(F(X)(X-\xi)^{-1}\), where the inverse is taken modulo \(H_7\). Here \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\).

Otherwise there exists one eligible \(y_0\in K\). **Every realization contains \(t y_0\) in its early grid.** In the zero-coefficient case it occurs at 11 by (4). In the nonzero-coefficient case it occurs at either 11 or 12 because it is one of the two distinct roots proved in (3). One must not count two extra grids by adding the results of the two cases.

There are now six distinct fixed early clean labels with known readings in \(K\). Write \(P_0\) for their degree-at-most-five interpolant of \(F/(X-\xi)\), and \(s\) for the remaining *physical* seventh abscissa. As a polynomial identity for interpolation on the unordered seven-element set,
\[
                 P_s(X)=\frac{(X-s)P_0(X)-F(X)}{\xi-s}.           \tag{5}
\]
In particular this does not interchange physical stages when \(t y_0\) occurs at 12 instead of 11. The [six-knot moment argument](../erk12-late-surplus-two-three-prefix-hermite-law/README.md#4-at-most-two-choices-for-the-seventh-clean-clock) applies to (5) independent of where \(s\) occurs: after multiplication by \(\xi-s\), its four moments \(m_j(P_s)=\int_0^1(1-X)^jP_s(X)\,dX\), \(2\le j\le5\), are
\[
 (1-s)(a_2,a_3,a_4,a_5)-(a_3,a_4,a_5,a_6),\qquad
 a_j\coloneqq m_j(P_0).                                           \tag{6}
\]
The true first entry is nonzero by the [primary nonzero-moment theorem](../erk12-late-surplus-two-three-primary-clock-recovery/README.md). Its moment direction must be \((1,3d,8d^2,20d^3)\) for \(d=1-c_{17}\ne0\). If the two coefficient vectors in (6) are independent, their projective line contains at most two such directions (the first three entries of three different directions have nonzero Vandermonde determinant). At least one of the three quadratic equations for the cubic curve therefore gives a nonzero polynomial of degree at most two in \(s\). If the coefficient vectors are dependent, the five consecutive \(a_j\) are not all zero by positivity for \(X(1-X)^2\), since \(P_0/X\) is a nonzero polynomial of degree at most four. A zero first vector gives no direction with nonzero first entry. A nonzero first vector and proportional second give a geometric sequence, which cannot have ratios \(3d,8d/3,5d/2\) for nonzero \(d\). This case supplies no actual grid. Thus there are at most two candidates \(s\), each of degree at most two over \(K\).

For every admissible early grid, \(P=P_s\) (or the uniquely reconstructed \(P\) in the first case) determines the late grid without any remaining arbitrary parameter. In fact \(d=m_3(P)/(3m_2(P))\) and \(\eta=m_1(P)/m_2(P)\). The [four-atom moment calculation](../erk12-late-surplus-two-three-three-clock-reverse-reconstruction/README.md#2-both-the-four-late-labels-and-the-pole-have-explicit-equations) recovers the half \(1-d\), double \(1-2d\), and one quadratic for the distinct clocks \(c_{13},c_{14}\), with nonzero leading coefficient. In the first case, adjoining the two early roots and the two late roots costs at most two quadratic extensions of \(K\); in the second, adjoin \(s\) and then the late pair. This proves the two-grid and field-degree assertions.

## 3. A clean at the terminal abscissa selects at most one grid

By the [four-position theorem](../erk12-late-surplus-two-three-no-early-clean-terminal/README.md), such an early representative must be at 11 or 12. Put \(s_*=1/t\) in **normalized** units. If \(\Upsilon(s_*)=0\), the other new clock must be its unique distinct second root. Indeed (3) proves this when \(A_{11,10}\ne0\); when \(A_{11,10}=0\), the adjacent swap and the four-position theorem forbid \(c_{11}=1\), so the distinct \(y\) is the other root by strictness. A repeated root or degree less than two leaves no candidate in this case.

If \(\Upsilon(s_*)\ne0\), the nonzero-coefficient case is impossible and 1 cannot be at 11. Equation (4) now forces \(c_{12}=1,\ c_{11}=t y_0\) with the unique other tenth-equation root \(y_0\). Either way the unordered early grid is unique and both new abscissae are in \(K\), by Vieta with the known first root. The late reconstruction just made is unchanged.

## 4. A moment equation using only the first ten original stages

The nonzero-coefficient branch has an additional shortcut. Let \(p\) be the scalar model of \(\mathbf g\) in normalized units. From the [original first-ten support calculation](../erk12-nineteen-protected-two-five-q-first-affine-late-charge-commutator/README.md#1-the-donor-charge-is-a-genuine-grade-five-input-with-literal-early-support), its clean value is \(p-\tau W\); more explicitly, \(p=P_*+5\tau B_r+(5\tau-\delta)E\) in the [regular inlet notation](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md). In particular \(p(0)=0,\ p(2)=-4\tau/3\ne0\). Here \(\tau=V(r-2)(r-z)/M_r\) with \(V\ne0\) the actual dirty-stage-eight entry. The true grade-six vector \(\widehat A\mathbf g\) has physical polynomial model
\[
                    S(X)\coloneqq\int_0^{X/t}p(v)\,dv.           \tag{7}
\]
Since (3) makes that vector zero through 12, \(S\) belongs to the [two-dimensional space of scalar models with such a zero prefix](../erk12-late-surplus-two-three-prefix-hermite-law/README.md#4-at-most-two-choices-for-the-seventh-clean-clock), which is exactly \(\operatorname{span}\{F,P\}\). It is nonzero with at least a double zero at the origin, whereas \(F\) has a simple zero there. Hence its \(P\)-coefficient is nonzero. The moments \(m_1(F),\ldots,m_5(F)\) vanish, and \(m_2(P)\ne0\); it follows that \(m_2(S)\ne0\) and one may use \(S\) **instead of \(P\)** to recover \(d,\eta\) and test the four Hermite moments. This is not a third independent prefix model.

For example, at the [original regular place of the inlet curve](../erk12-late-surplus-two-three-finite-inlet/README.md#2-a-one-place-check-of-the-generic-point-of-m135), \(p=1009,\ (t,z,r,x)=(1004,6,187,230)\) in the residue field. The two tenth equations have gcd \(X-230\), ruling out a second root. The four moments of (7) are \(364,396,847,490\); their three Hermite quadratic residuals are \(690,518,806\), all nonzero. This excludes both connecting-coefficient alternatives at that regular place without adjoining either eleventh-stage root. It is not a check at every algebraic specialization.

Run `PYTHONDONTWRITEBYTECODE=1 python3 check.py` (SymPy and python-flint) for the symbolic support, multiplicity, and Vandermonde checks and for an independent reconstruction of the original finite-place example. The cold replay took 1.793 seconds on the reference machine. This is a mathematical proof with an exact arithmetic replay, not a new unrestricted stage bound or a native Lean theorem.
