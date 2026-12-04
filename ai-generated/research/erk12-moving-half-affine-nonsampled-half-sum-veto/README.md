# A nonsampled affine half row with first-two clock sum \(1/2\)

Keep the same fixed rational half front, literal first two adjoint identities and distinct off-anchor first eight clocks. The half row is a nonconstant affine multiple of \(\eta\) with pole \(\rho\) not at a first-eight clock. This result only covers \(t+y=1/2\), where \(t,y\) are the first two literal donor clocks. It does not cover an arbitrary nonsampled pole.

As in the general affine Gaussian reduction, the original half marks make the first-eight state \(Bh\) have the form \(K P_h/(X-\rho)\), where \(\deg P_h\le4,5,6\) for \(h\in H_6,H_7,H_8\) respectively. The five size-six moments force the rational moment functional to be precisely the Gaussian rule on the four roots of \(W\), reweighted by \(1/(\lambda-\rho)\); in particular \(W(\rho)\ne0\). The two Gaussian source cubics give \(P_h=(X-\rho)\widehat h+\kappa_h W\) for the two size-six sources, with at least one nonzero \(\kappa_h\). This also proves \(W(t)\ne0\); \(W(y)\ne0\) follows from the two true \(H_7\) target equations if \(y\) were a node, as in the other affine write-ups.

Let \(U=(X-t)(X-y)\), \(v_0=ty\), and \(W_m=W/66\). Set \(Z_0,Z_1=(\widehat{K U}/U)\bmod W,\ (\widehat{K XU}/U)\bmod W\), using the same adjugate scale for both. Multiplying by \(X-\rho\) modulo \(W\) transforms \(Z_i\) into \((X-\rho)Z_i-\operatorname{lc}_3(Z_i)W_m\). These two transformed polynomials must vanish at the third actual clock \(w=c_2\). Since \(t+y=1/2\), the actual size-six companion is \(16KU\). Its quotient degree restriction gives
\[
 \rho=\frac{[X^2]Z_0+2[X^3]Z_0}{[X^3]Z_0}.
\]
The replay checks that the two coefficients cannot both vanish. Substituting this pole into the two original \(w\) conditions, their exact resultant in \(w\) factors in \(v_0\). Only one factor of degree eight can vanish: the discarded degree-four factor divides the multiplication determinant of \(U\) modulo \(W\), and the discarded degree-twelve factor forces \(W(\rho)=0\). Divisibility is verified exactly.

**An additional actual \(H_7\) direction.** As in the compensated-\(q_1\) argument, the two \(H_6\) extension states split as \(K Q_h(c)+P_h(\rho)V\) plus an irrelevant terminal value, where here \(V_i=K(c_i)/(c_i-\rho)\) on the first eight, and \(V_8=V_9=0\). The actual two-extension moments therefore determine the model source for \(BV\) to be
\[
 v_*=\frac{K(1-W/W(\rho))}{X-\rho}.
\]
Indeed the difference from this source is proportional to \(J_Xh-K\widehat h\), which has zero moments against \((1-X)P_4\); its single extension contributes zero through the needed marks. Actual half equality through size ten after the analogous extra extension, with zero or one additional root leaf, implies that the first-eight numerator of \(BV\) has degree at most five and its Gaussian residues be \((X-\rho)\widehat{v_*}\). This statement uses true original half profiles and the one-extension rules for lower decoder terms, not a freely prescribed auxiliary source.

Let \(T=(X-t)(X-y)(X-w)\). Subtract from \(V\) the vector \(K\) times the quadratic interpolant of \(1/(X-\rho)\) on the first three donors. Its first three inputs vanish, so its \(B\)-state vanishes at the first four receivers. Its continuous model source, up to the nonzero factor \(T(\rho)W_m(\rho)\), is the polynomial \(K p_\Delta\) with
\[
 p_\Delta(X)=\frac{T(X)W_m(\rho)-W_m(X)T(\rho)}{X-\rho}.
\]
Its state numerator is divisible by \(U\), with quotient degree at most three, and must vanish at \(w\) and \(d=c_3\). The corresponding quotient is \(((X-\rho)\widehat{Kp_\Delta}/U)\bmod W\). Therefore this quotient divided by \(X-w\) and the literal \(H_7\) top quotient for \(KU(X-w)\), also divided by \(X-w\), must share a root \(d\).

At prime 97 the degree-eight necessary projection retains degree. For every residue factor the pole denominator is a unit, at least one \(w\) equation retains full degree, and the gcd gives a unique \(w\). The multiplication and \(W(\rho)\) denominators are units. The first top quotient in \(d\) retains degree two; none of its roots can satisfy the additional quotient, by the field gcds. This guarded reduction excludes the actual chart because the preserved leading coefficients make the relevant clocks integral at a prolongation of the prime valuation. No unscoped stage bound or Lean theorem is claimed.

Replay engineering check: field zero and nonzero controls are asserted, and field values are compared explicitly against zero. The arithmetic uses no truthiness of raw finite-field elements.
