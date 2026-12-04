# Sampled slot five without a repeated unit

This is the no-repeat counterpart of the sampled slots 4–7 packet: fixed half front, literal first two adjoints, nonconstant barycentric half row, first eight distinct off-anchor and **nonunit** clocks, then half and final unit. The pole \(\rho=c_5\) is sampled with nonzero output mass. The existing local column argument at the pole proves exactly that the last two off-unit clocks \(f=c_6,g=c_7\) are the roots of the right Radau polynomial
\[
 R_2(X)=(X-\rho)^2-\frac45(1-\rho)(X-\rho)+\frac1{10}(1-\rho)^2.
\]
Indeed those two clock evaluations and the final unit match the five original column moments through degree four. This is independent of any scalar quadrature surplus.

The same original \(H_6,H_7\) early constraints determine the projected clocks \(t,y,w,d\): no spike occurs before them. Let \(T_4=(X-t)(X-y)(X-w)(X-d)\). For actual source \(KT_4\in H_8\), its first-state polynomial quotient is \(T_4(a_0+a_1X)\) with one possible spike at \(\rho\). Its three genuine moments determine the Cramer numerators of \(a_0,a_1\) through the matrix with columns for \(T_4,XT_4,\rho^r\), \(r=0,1,2\). The fifth literal receiver \(e=c_4\) is not the spike and its state vanishes. Thus \(a_0+a_1e=0\) in the undivided Cramer form. The replay verifies that the linear numerator retains a unit leader in every guarded residue field.

Define the literal size-ten source \(h=K T_4 (X-e)(X-\rho)\), the degree-ten polynomial \(M=(X-1)h\), and the **twelve-distinct-clock** nodal polynomial \(N=M R_2\). The scalar quadrature is exact through degree eleven and has error \(-\sigma\) at degree twelve, now \(\sigma=\int N\) (not \(\int XN\)). The same actual H10 marked gate as in the prior sampled packet applies, with \(A_i=\int X^i h\), \(D=3(A_0-2A_1+A_2)\), \(L=A_0-3A_2+2A_3-2\sigma\). The difference is the scalar weight normalization at \(g\):
\[
 N'(g)=(g-1)/\eta_7,\qquad
 (g-\rho)b_8\ell_1=(g-1)\int M(X)(X-f)\,dX .
\]
Here \(\ell_1\) is the slope of the affine half row, and the second identity uses the actual donor-7 tap. Thus the correct undivided extra marked condition is
\[
 (g-\rho)(Dg-L)-(g-1)^2\int_0^1 M(X)(X-f)\,dX=0.
\]
It checks weighted paths of actual \(Bh\) including the half, not just the pure Radau moments.

The guarded 113 computation has the same 120 residue conjugate degrees as the earlier sampled late-slot packet, with unit leading coefficients for \(t,y,w,d\) and now the Cramer equation for \(e\). Substituting the Radau sum to write \(f\) in terms of the monic quadratic variable \(g\), the final actual marked condition has a nonzero norm in each residue field. Successive integrality gives the exact char-zero obstruction. This excludes only sampled slot five without a repeated unit; earlier sampled no-repeat slots and the arbitrary nonsampled affine branch remain distinct.

Replay engineering check: field zero and nonzero controls are asserted, and field values are compared explicitly against zero. The arithmetic uses no truthiness of raw finite-field elements.
