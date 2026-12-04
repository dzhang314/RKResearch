# The affine marker has no shared root at the origin

**Theorem.** On the real nineteen-stage ERK12 late-surplus, full-spread, one-adjoint-escape chart with head lengths \((2,3)\), the affine marker cannot vanish at zero. This holds whether the shared root would be active or inactive. Combined with the [nonzero-inactive exclusion](../erk12-late-surplus-two-three-inactive-shared-root-origin-only/README.md) and the [early-label census](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md), the marker is either coprime to \(F\), or its shared root is **nonzero, active, and equal to \(a\) or \(b\)**. The two exclusions are independent: the present theorem does not, by itself, exclude a nonzero inactive root. The unrestricted real stage bound is unchanged.

Assume that the monic affine marker is \(X\). Its six-root polynomial is \(F(X)=XD_5(X)\), with \(D_5=(2X-1)(66X^4-132X^3+84X^2-18X+1)\). Every nonzero nonterminal clean reading equals \(D_5(c_i)\). At physical stage 1 the actual head is zero, **not** the continued value \(D_5(0)=-1\); this follows from strict stage advancement, not inactivity. Seven distinct clean abscissae occur through physical 12, with the last two both new. We will keep that one discrepancy at the origin and use the original advance at 11. Both are needed: the small number of possible inlet fields alone is not a contradiction.

## 1. Only four scale fields need examination

Write \(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\). Retain the original polynomial equations \(f_r=R_3=A_2=Z_q=0\) and, crucially, the [remaining irreducible component](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) \(M_{135}(z,r)=0\) of degree 85 in \(r\). Define
\[
 S_0(z,t)\coloneqq\frac{z^3(3z^2-15z+20)D_5(2t)-16D_5(zt)}{z-2},
 \qquad
 N(z,t)\coloneqq\frac{\operatorname{prim}\operatorname{Res}_r(f_r,R_3)}
                          {z^{29}(z-2)^{17}}.                          \tag{1}
\]
The [original affine calibration](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) gives \(S_0=0\) when its root is zero. The removed factors of \(N\) and the denominator of \(S_0\) are nonzero physically. Both polynomials in (1) are computed in characteristic zero.

The irreducible factors of \(N\) are three purely \(z\)-dependent factors and three mixed factors. The former, \(z-3,3z-5,9z^2-46z+60\), cannot vanish: the [two rational ratios](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md) are already excluded, and the quadratic has negative discriminant. Eliminate \(z\) between \(S_0\) and **each** mixed factor. Factoring the actual rational projections gives:

| bidegree of the factor in \((z,t)\) | degrees of irreducible scale polynomials, with multiplicities |
|---|---|
| \((26,10)\) | \(1,4,145\) |
| \((81,85)\) | \(1^{(26)},4^{(3)},512\) |
| \((3,5)\) | \(25\) |

The degree-one factor is \(t\), physically nonzero; the two quartics are the same polynomial. Thus the four rows below cover every possible scale, including every conjugate real embedding. Irreducibility is checked by exact factorization; it is not inferred by sampling real roots.

## 2. Exclude three fields and recover the inlet on the fourth

Work over each candidate number field \(\mathbb Q(t)\). Select the indicated simple irreducible factor of its defining polynomial modulo 109; the polynomial retains full degree. This gives an extending place of that field. The marker polynomial \(S_0\) in \(z\) retains its degree 4 and has unit leader there, so every actual \(z\) is integral. Subsequent gcds are taken over the indicated residue field, never by guessing one possible residue of another stage.

| scale degree | chosen residue factor in \(t\) | next necessary computation |
|---|---|---|
| 4 | \(t+69\) | after exact deflation of \(z-2\), \(\gcd_z(S_0/(z-2),N)=1\) |
| 25 | \(t^2+25t+33\) | linear \(z\)-gcd; reduced \(r\)-degrees \(3,16,85\) of \(f_r,R_3,M_{135}\), joint gcd 1 |
| 145 | \(t^2+93t+70\) | linear \(z\)-gcd; same \(r\)-degrees \(4,18,85\), joint gcd 1 |
| 512 | \(t+48\) | linear gcds give \((z,r,t,x)=(30,10,61,99)\pmod {109}\) |

For the first row, the quartic is \(H_4(t)=528t^4-528t^3+180t^2-24t+1\). In characteristic zero \(S_0(2,t)=-320tH_4(t)\), so **within that field** divide by \(z-2\), which is physically nonzero. The remaining cubic still has unit leader. The next two rows use the unit leading coefficient of \(M_{135}\), so the degree drop of both other \(r\)-equations in degree 25 loses no possible nonintegral \(r\). In degree 512 the same unit leader applies, and the original \(x\)-equations \(A_2,Z_q\) retain degrees two and three and have a linear gcd. Thus every actual inlet over that number field reduces as stated.

## 3. Two incompatible equations for the actual eleventh clock

Let \(y\coloneqq c_{11}/t\). The previous step did not use a tail coefficient or select an eleventh root. We now produce two equations in this same \(y\), one from the original strictly lower triangular tableau and one from the four measured adjoint clocks.

**The original stage-11 advance.** Use the [grade-five input zero through 10](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md#2-use-the-fifth-independent-seventh-grade-direction), with the formulas there for \(K,E_r,E,B_r,B_*,C_*,\tau,\delta,\Psi,D\). At each new nonzero clean \(Y\), its true normalized advance is
\[
 \Psi(Y)M(Y)-K(Y)^2/2-\delta B_*(Y),\qquad
 M(Y)\coloneqq-\frac{2D_5(tY)}{3\Lambda'}-5B_r(Y).                  \tag{2}
\]
Indeed the normalized marker is \(3\Lambda'Y\); the formula for the head divides the common \(Y\) only at a **nonzero** clean. Its slope at the good place is 14. The three other required divisors \(M(r),E(x),3z^2-15z+20\) are units; explicitly \(M(r)=35,\ E(x)=101\), and \(D(r)=13,\ D(x)=54\). Since the input vanishes on the first ten original coordinates, (2) is zero through 11 by strictness. As a polynomial it vanishes at the four distinct older nonzero cleans \(2,z,r,x\); divide by these four factors, not by its value at the origin. The resulting equation at the new clean is quadratic, with reduced polynomial in ascending order
\[
 40+91y+46y^2=0.                                                       \tag{3}
\]
This is the [original finite-eleventh equation](../erk12-late-surplus-two-three-finite-eleventh/README.md), after cancellation of the common homogeneous marker factor. The four monic divisions are exact over the inlet field, and the leader in (3) is a unit. Thus the actual \(y\), not assumed rational, is integral at an extension of the place. We did not discard a vanishing actual stage-11 charge or assume a particular incoming tap.

**The corrected moment line.** Write \(k=c_{12}\) in physical units and set
\[
 B_4(X)\coloneqq(X-2t)(X-zt)(X-rt)(X-xt),\qquad
 B_y(X)\coloneqq B_4(X)(X-ty).                                       \tag{4}
\]
The actual primary interpolant agrees with \(D_5\) on the six nonzero early cleans and takes value 0 instead of \(-1\) at the origin. Its correction is therefore a scalar multiple of \(B_y(X)(X-k)\). The seven-node Lobatto mass at zero is \(1/42\), and \(m_j(D_5)=-1/42\) for \(2\le j\le5\). As in the [corrected moment calculation](../erk12-late-surplus-two-three-inactive-shared-root-origin-only/README.md#a-new-early-label-remove-its-lobatto-mass-before-forming-the-moment-line), let
\[
 s_j(y)\coloneqq m_j(B_y)-B_y(0)/42
 =m_j(X B_4)-ty\,[m_j(B_4)-B_4(0)/42]\qquad(2\le j\le6).             \tag{5}
\]
Here \(m_j(Q)=\int_0^1(1-X)^jQ(X)\,dX\). To see the sign, the interpolant is \(D_5-B_y(X)(X-k)/[kB_y(0)]\); its \(j\)th moment is \(-[(1-k)s_j-s_{j+1}]/[kB_y(0)]\). Both factors in that denominator are nonzero because all seven early clean abscissae are distinct. This derivation uses only the first-stage zero reading and remains true if the origin is active later.

The [primary Hermite identities](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) now force the line through the two scaled moment rows to meet the cubic \((1,d,d^2,d^3)\). Each \(s_j(y)\) is affine in \(y\), so the [three-by-three incidence determinant](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md#a-sixth-clean-abscissa-would-force-a-line-to-meet-a-cubic) has degree at most six in the unknown stage-11 clock. Its value at that clock must be zero. At the degree-512 place the polynomial reduces to
\[
 70+43y+27y^2+60y^3+27y^4+30y^5+105y^6.                             \tag{6}
\]
Equations (3) and (6) have gcd one over \(\mathbb F_{109}\), hence have no common root even in its algebraic closure. This contradicts the integral reduction of the same physical \(y\). No free tableau coefficient has been specialized and no sign, genericity or distinct-root hypothesis has been imposed on the quadratic.

The replay uses exact characteristic-zero factorization, exact finite-field arithmetic and original chart theorems, not floating point or a new Lean formalization. Run `python3 check.py` and compare with `check.expected.txt`.
