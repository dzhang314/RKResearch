# Slot-three sampled affine pole: cubic tail and next-clock obstruction

This extends the separately verified sampled-pole slots 4–7 result by one earlier slot. Keep the same fixed front, literal first two suffix-adjoint identities, distinct first eight off-anchor clocks with exactly one unit, then half and unit, and nonzero suffix masses. The affine half row is nonconstant and has a sampled nonunit pole at \(c_3=\rho\), with positions counted from zero. No polynomial size-six lift is assumed. The program is standalone relative to the same public forward-profile packet.

The proof of the slots 4–7 result shows that \(W(\rho)=0\) and that the actual \(\rho\) donor column matches the uniform interval \([\rho,1]\), scaled by its output mass, in all five moments through degree four. It also gives the same early \(t,y,w\) projection at a pole in slot 3: all three receivers \(t=c_0,y=c_1,w=c_2\) are before the spike. Thus on the three other Gaussian nodes, the size-six companion polynomial quotient and both size-seven quotients give the same equations modulo \(W_\rho=W/[66(X-\rho)]\) as before. The exact root projection has degree 30 over \(\mathbb Q(\rho)\); reducing at 113 gives the same 120 guarded residue conjugates. In particular none of \(t,y,w\) can be the unit.

Let \(U_3=(X-t)(X-y)(X-w)\) and \(C=K U_3(X-1)\). Let \(P\) be the monic cubic whose roots are the three off-unit clocks among the first eight *after* slot 3. All remaining clocks on the scalar quadrature rule are already specified, so the scalar nodal polynomial is
\[
 N=C(X)(X-\rho)P(X).
\]
The actual scalar order conditions give \(\int_0^1 (X-\rho)CP=0\). The actual column moments at donor \(c_3=\rho\) give \(\int_\rho^1(X-1)P=0\): the integrand polynomial vanishes at all off-unit recipients and at the unit, and the half coefficient is zero. These are the first two affine equations in the other coefficients of \(P\).

For the third equation, take the literal size-seven short-child combination \(h=KU_3\). Write \(U=(X-t)(X-y)\), \(Z_0=(\widehat U/U)\bmod W_\rho,\ Z_1=(\widehat{XU}/U)\bmod W_\rho\), at the two original size-seven projections. The polynomial quotient of the actual \(h\) state is \(Q=U(Z_1-wZ_0)\); this follows by its first three zero values and the three Gaussian moments away from the spike. At the recipient \(\rho\) the *total* state is still zero, so the added spike value is \(-Q(\rho)\). With \(A=(1-X)K\) and \(\omega_\rho\) the nonzero Gaussian mass at \(\rho\), the moment at this Gaussian node gives
\[
 b_\rho A(\rho) Q(\rho)=\omega_\rho\bigl(Q(\rho)-\widehat{U_3}(\rho)\bigr).
\]
The interpolatory scalar weight is \(b_\rho=\int_0^1 CP/[C(\rho)P(\rho)]\). Clearing this known nonzero denominator gives the third affine equation in \(P\)'s coefficients. This spike equation does not assert that the cubic part of the state vanishes at the spike; it is the true value including the spike that vanishes.

Finally use \(h=K U_3(X-\rho)\) in the actual size-eight short-child span. Its actual first five receiving values are zero. Its polynomial quotient has the form \(U_3 R_2\), with \(R_2\) quadratic, because its states at \(t,y,w\) vanish and \(K\) is nonzero at these three distinct clocks. At the sampled pole its spike is minus the polynomial value. The three actual consecutive moment equations for the coefficients of \(R_2\) therefore have entries
\[
 \int_0^1 A(X)X^{r+k} U_3(X)\,dX
 - b_\rho A(\rho)\rho^{r+k}U_3(\rho),\qquad r,k=0,1,2,
\]
and target \(\int_0^1(1-X)X^r J_X h\,dX\). The next physical receiver \(e=c_4\) is distinct from \(t,y,w,\rho\), so \(R_2(e)=0\). It must simultaneously equal 1 or be a root of \(P\). Hence the literal polynomial of the three Cramer numerators must have a common root with \((X-1)P\); this remains a necessary condition even when the moment determinant vanishes.

The exact replay over the four residue roots of \(W\) modulo 113 proves that the affine system for \(P\) has invertible determinant in every one of the 120 residue degrees and that \(C(\rho)P(\rho)\ne0\). The \(R_2\) numerator is coprime to \((X-1)P\) in every field. The previously checked projection leading guards make \(\rho,t,y,w\) integral at a prolongation of the 113-adic valuation and the invertible residue determinant makes \(P\) integral. Thus \(e\) is integral as well by its monic polynomial, and any actual solution would yield a forbidden common residue root. This is a guarded exact exclusion of sampled slot 3. Earlier sampled and genuinely nonsampled poles remain separate; no unrestricted stage-count result or Lean theorem is claimed.

Replay engineering check: field zero and nonzero controls are asserted, and field values are compared explicitly against zero. The arithmetic uses no truthiness of raw finite-field elements.
