# A shared reverse double cannot use an extra early dirty representative

**Theorem.** In the real nineteen-stage late-surplus full-spread one-adjoint-escape ERK12 chart \((2,3)\), an active shared root at the measured reverse double must already have a **clean** representative among physical 1–12. The other alternative in the [rigid chronology](../erk12-late-surplus-two-three-rigid-final-seven/README.md), two early dirty representatives on this clock in the same status and no early clean there, is impossible. The proof treats both original orders (extra dirty at 11 and new clean at 12, or the reverse) and all choices of which dirty block repeats. It does not exclude an active shared double with an early clean, a shared root at other measured labels, or nineteen stages generally.

The key point is that the six early clean clocks in this case are roots of a single low-degree polynomial with three independently prescribed integrals. Four of its roots are already known physical stage values. Removing them leaves a monic quadratic. Thus a three-by-three determinant must vanish **before** reconstructing the two remaining roots, the extra dirty row, or any incoming tableau coefficients.

## 1. The physical six-root hull forces a cubic equation in the fourth dirty clock

Write \(t=c_3\ne0,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\). The known early clean clocks are \(0,2t,zt,rt,xt\); the sixth \(j\) belongs to the one new clean among 11 and 12. The other of those two stages is the repeated dirty at the shared clock \(\xi\). In particular \(\xi\ne2t\): the required clean at \(2t\) already occurs at physical 5. Every dirty clock is nonzero (the original quadratic defect is at \(c_2\ne0\) and the four cubic-defect clocks are \(t,2t,zt,rt\ne0\)); thus \(\xi\ne0\). Since \(\xi\) is the physical reverse double, the half has reflected abscissa \(d=(1-\xi)/2\).

The [six-label prefix construction](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md#3-construct-the-polynomial-from-the-actual-early-prefix) gives the monic scalar model
\[
 H_6(X)=B(X)(X-xt)(X-j),\qquad
 B(X)\coloneqq X(X-2t)(X-zt)(X-rt),
\]
of a genuine grade-six input zero through 12. The dirty correction is valid on *both* same-status representatives: the polynomial has the same value there and the true indicator clears both. No actual measurement at the pole is replaced by a polynomial continuation. The [Hermite law](../erk12-late-surplus-two-three-prefix-hermite-law/README.md) imposes \(\ell_i(H_6)=0\), where
\[
 m_i(P)\coloneqq\int_0^1(1-X)^iP(X)\,dX,\qquad
 (\ell_3,\ell_4,\ell_5)\coloneqq
  (m_3-3d\,m_2,\ m_4-8d^2m_2,\ m_5-20d^3m_2).
\]
Therefore
\[
 K(z,r,t;\xi)\coloneqq
      \det\big[\ell_i(X^h B)\big]_{i=3,4,5;\ h=0,1,2}=0.        \tag{1}
\]
Indeed the nonzero coefficient vector of the monic quadratic \((X-xt)(X-j)\) lies in its kernel. No independence or genericity of its columns, inequality involving \(x,j\), or division by a moment is used. After clearing constant denominators, \((\deg_z,\deg_r,\deg_t)K=(3,3,9)\). The entries are obtained from \(\int X^k(1-X)^i=k!i!/(k+i+1)!\).

## 2. Combine the three original, independent necessary conditions

The original [regular clean inlets](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) and [early projection](../erk12-late-surplus-two-three-finite-inlet/README.md) require \(f_r(z,r,t)=R_3(z,r,t)=0\). Here \(R_3\) is the original resultant in \(x\) of the physical clean-ten quadratic and cubic marker equation, with no assumption that the marker is nonshared. The known degrees in the now-eliminated variable \(r\) are \(4,18\).

For the shared marker write \(F(X)=XD_5(X)\), where
\[
 D_5(X)=(2X-1)(66X^4-132X^3+84X^2-18X+1).
\]
Since \(\xi\ne0\) one has \(D_5(\xi)=0\). The native affine calibration at \(2t,zt\), evaluated at its root \(\xi/t\) and cleared of its known nonzero clock denominators, gives
\[
 (zt-\xi)z^2(3z^2-15z+20)D_5(2t)
                         +8(\xi-2t)D_5(zt)=0.                   \tag{2}
\]
Let \(S(z,t;\xi)\) be the polynomial obtained from (2) by dividing \(z-2\) and \(2t-\xi\), up to nonzero constant normalization. The first divisor is a polynomial factor and nonzero at every candidate. The second divides in the field \(D_5(\xi)=0\) and is nonzero here **because no early clean has clock \(\xi\)**. The replay checks the exact division separately at the midpoint and the pseudo-division identity modulo the quartic in the nonmidpoint case. The residual polynomial has degrees four in \(z\) and five in \(t\). In particular this division cannot simply be transferred to a shared root at the \(2t\) clean.

Use primitive integer normalizations to form the two inner projections
\[
 N_1=\operatorname{Res}_r(f_r,K),\qquad
 N_2=\operatorname{Res}_r(f_r,R_3),
\]
and then \(U=\operatorname{Res}_z(S,N_1),\
V=\operatorname{Res}_z(S,N_2)\). An actual nonzero \(t\) must satisfy \(U(t)=V(t)=0\). This is only a necessary implication, so possible extraneous roots do not compromise it. Use the Sylvester polynomials with their original degrees at each step; a later degree drop cannot remove a common affine root from these necessities. The exact inner degrees \((\deg_z,\deg_t)\) are \((24,45)\) and \((195,125)\); \(N_2\) is calculated in characteristic zero, not inferred from a numerical sample.

## 3. Remove the zero clock before reducing

A coprime reduction argument would not be valid if \(t\) could vanish or escape to infinity under the chosen valuation. The proof pays *both* guards.

* **Midpoint.** For \(\xi=1/2\), the direct characteristic-zero polynomial \(U\) has degree \(222\) and exact valuation \(25\) at \(t=0\). At prime 107 its reduction retains both endpoints, and \(V\bmod107\) has degree 1069. The monic gcd of the two reductions is exactly \(t^{25}\).
* **All four nonmidpoint roots.** The quartic \(D_4=66X^4-132X^3+84X^2-18X+1\) is irreducible over \(\mathbb Q\). Work in the whole field \(\mathbb Q[e]/D_4\), not four independent approximations to its real roots. The coefficient of \(t^i\) in the generic fixed-degree \(z\)-resultant is a polynomial of degree at most \(24\cdot5+4\cdot12=168\) in the formal parameter \(e\), as \(\deg_eS=5,\ \deg_eN_1=12\). At 169 distinct ordinary integers, chosen with the original \(z\)-degrees 4 and 24 intact, exact univariate-in-\(t\) resultants all have degree at most 222. This proves the same bound identically before passing to the field. Exact Newton interpolation of the 25 lowest coefficients, reduced in \(\mathbb Q[e]/D_4\), gives zero through \(t^{23}\) and a **nonzero** coefficient of \(t^{24}\). At the simple place \(e=71\bmod109\), \(U\) retains degree 222 and exact zero-clock valuation 24. Its gcd with the degree-1069 reduction of \(V\) is exactly \(t^{24}\). These integer interpolation points reconstruct coefficient polynomials; they are not samples of hypothetical methods.

In the two cases, put \(m=25,24\), respectively. Since actual \(t\ne0\), it must be a root of \(U/t^m\) in characteristic zero. At the indicated place this polynomial has integral coefficients and both its leading and its constant coefficient are units: the former follows from the proved degree-222 bound and the nonzero reduced top coefficient, the latter from the exact vanishing through degree \(m-1\) and the nonzero reduced degree-\(m\) coefficient. The coefficients are in the local ring by the integer Sylvester construction (all cleared rational constants at the midpoint are units here). Along any extending place, dividing by the leading unit makes \(t\) integral. Applying the same argument to the reciprocal polynomial, whose leader is the unit constant coefficient, makes \(1/t\) integral as well. Such a place exists because \(t\) is now known algebraic over the base field. Hence the image of \(t\) is nonzero in the residue algebraic closure. It would have to annihilate both \(U/t^m\) and \(V\), but those reductions have gcd one. The outer computations directly reduce \(S,N_1,N_2\) and check the true \(z\)-degrees \(4,24,195\), so the comparison did not silently replace a padded resultant by a lower-degree one.

This eliminates the extra-dirty shared-double branch at the midpoint and across the full irreducible quartic field. No coefficient of an arbitrary real tableau was specialized. This is a written characteristic-zero proof with an exact arithmetic replay, not a native Lean theorem or an unrestricted stage-count change.
