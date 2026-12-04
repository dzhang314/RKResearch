# Slot-two sampled affine pole: actual spike constraints and terminal gate

Keep precisely the fixed half-front and first-adjoint hypotheses of the sampled slots 4–7 exclusion. Number suffix positions from zero. This excludes a sampled nonunit affine pole at \(c_2=\rho\), not other architectures. The earlier sampled-pole proof supplies \(W(\rho)=0\), the cubic/quartic/quintic plus spike shape for \(H_6,H_7,H_8\) states divided by \(K\), and divisibility of the marked adjoint defects \(q_s-q_s^*\) by \(X-\rho\) in barycentric coordinates for \(s=2,3,4\). The replay rechecks the literal short-child spans from the original trees.

**Early spike constraints.** Write \(t=c_0,y=c_1\), \(U=(X-t)(X-y)\), and \(W_\rho=W/[66(X-\rho)]\). Both early receiving states are before the spike, so the companion \(K[(4X-1)^2-(4t-1)^2]\) gives the same quadratic coefficient condition \(G_4=0\) modulo \(W_\rho\) as in the sampled slots 4–7 argument. The actual \(H_7\) profiles for \(KU,KXU\) now have ordinary polynomial quotients \(Q_0=U Z_0,Q_1=U Z_1\), with \(Z_i\) the two quadratic quotients of their Gaussian cubic targets by \(U\) modulo \(W_\rho\). These identities follow from the first two zeros and Gaussian moments at the three nonpole Gaussian nodes; the target cubics and the two \(W_\rho\) divisor exclusions are the same as before. The actual values at the receiving pole are zero for both sources, so their added spikes are \(-Q_i(\rho)\). If \(\gamma=b_\rho(1-\rho)K(\rho)\) and \(\omega_\rho\) is the Gaussian mass at \(\rho\), then
\[
 \gamma Q_i(\rho)=\omega_\rho\bigl(Q_i(\rho)-\widehat{X^iU}(\rho)\bigr),\qquad i=0,1.
\]
Eliminating \(\gamma\) gives a bidegree-\((4,4)\) equation after clearing the common multiplication determinant. Its exact resultant with \(G_4\) in \(y\) has \(t\)-degree 24, and its nonzero degree-18 quotient after removing \(W_\rho(t)^2\) must vanish for an actual tableau.

The next receiver \(d=c_3\) is not the spike. The actual \(H_7\) state for \(KU(X-\rho)\) vanishes there, so \(d\) is a root of \(Z_1-\rho Z_0\). The next receiver \(e=c_4\) is a root of another quadratic: for \(h=KU(X-\rho)(X-d)\), its actual \(H_8\) polynomial quotient is \(U(X-d)R_2\) for a quadratic \(R_2\). Its spike is minus its polynomial value at \(\rho\). Thus the three consecutive moments for \(R_2\) have the coefficients
\[
 \int_0^1 (1-X)K X^{r+k} U(X-d)\,dX
 -\gamma\rho^{r+k}U(\rho)(\rho-d),\qquad r,k=0,1,2 .
\]
The targets are \(\int_0^1 (1-X)X^r J_Xh\,dX\). At the literal receiving \(e\) the state is zero, hence the three Cramer numerators as a polynomial in \(e\) must vanish. The replay shows one \(Q_i(\rho)\ne0\) and computes \(\gamma\) by its actual spike equation at every guarded residue tuple.

**Late scalar mesh and the extra marked order condition.** The replay certifies that the early unit is not any of \(t,y,d,e\), and \(\rho\ne1\). Nor can it be \(c_7\), since \(B_{8,7}\ne0\) for a nonconstant affine half row with pole at \(c_2\), whereas \(c_7=1\) would force \(b_8 B_{8,7}=b_7(1-c_7)^2=0\). Thus the unit is at 5 or 6. Write \(f\) for the other off-unit clock and \(g=c_7\), and define \(N_8=K U(X-\rho)(X-d)(X-e)\), \(N_9=(X-1)N_8\), \(N=N_9(X-f)(X-g)\). The equations \(\int_0^1 N=0\) and
\[
 \gamma\bigl(N/(X-\rho)\bigr)(\rho)
  =(1-\rho)K(\rho)\int_0^1 N/(X-\rho)
\]
are linear in \(s=f+g,\ p=fg\); the second is the literal scalar quadrature weight identity at the sampled pole. The replay verifies the determinant is a unit in all residue branches. Let \(\sigma=\int_0^1 XN\), which is not fixed here.

Let \(h=K\prod_{i=0}^5(X-c_i)\), a monic degree-nine literal \(H_{10}\) combination whose first seven receiving states vanish. Its half state is \(\ell_1\), by the actual half row \(\eta\ell_1(X-\rho)\) and the degree-seven barycentric leading-coefficient identity. Put \(k_0=b_8\ell_1\). The two original moments of \(Bh\) see only receiver \(g\), half, and terminal unit. Therefore its second marked moment is
\[
 M_1-g(M_0-M_1)+\tfrac12 k_0(g-\tfrac12),\qquad
 M_i=\int_0^1 X^iJ_Xh\,dX .
\]
On first eight coordinates \(q_2-q_2^*\) is proportional to \(B_8\) because its affine factor vanishes at \(\rho\). At donor 7 the two actual remaining taps give proportionality coefficient \(b_8(4g-1)/12\); the half input \(h(c_8)\) is zero. Thus the same actual marked moment equals \(M_2+\sigma/3+k_0(4g-1)/12\). Nodal differentiation at \(g\) and the \(q_0,q_1\) condition at donor 7 give
\[
 (g-\rho)k_0=(1-g)^2\int_0^1 N_9(X)(X-f)\,dX .
\]
Consequently, with \(A_i=\int_0^1 X^i h\), a necessary undivided gate is
\[
 (g-\rho)\big[\,3g(A_0-2A_1+A_2)-(A_0-3A_2+2A_3-2\sigma)\,\big]
 -(g-1)(1-g)^2\int_0^1 N_9(X)(X-f)\,dX=0 .
\]
Here \(h=N_9\) when the unit is at 5, and \(h=N_8(X-f)\) when it is at 6. The replay tests the two *different* actual terminal cases.

**Guarded exact computation.** At 131 the four roots of \(W\) are \(21,41,91,111\). For every residue pole the \(t\)-projection retains degree 18, and the \(y\) companion retains degree two with a unique gcd root. This gives 72 residue degrees across the four poles. Both next-clock quadratics retain unit leads in succession; their values at 1 are units, and the early coordinates also avoid 1. The marked gate at each terminal placement, reduced in the successive quadratic algebras for \(d,e,g\), has nonzero norm in each residue field. Each such nonzero norm certifies a unit even if a quadratic splits. The successive leading guards, the actual scalar solve's unit determinant, and \(g^2-sg+p=0\) ensure integrality in a prolongation of the 131-adic valuation, so a real exact solution would have a forbidden residue. This concludes the scoped slot-2 exclusion; no general bound or Lean verification is claimed.

Replay engineering check: field zero and nonzero controls are asserted, and field values are compared explicitly against zero. The arithmetic uses no truthiness of raw finite-field elements.
