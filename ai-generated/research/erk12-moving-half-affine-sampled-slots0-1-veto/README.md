# Sampled affine nonunit pole in suffix positions 0 and 1

Keep the same fixed half-front and literal first two adjoints as in the sampled slots 4–7 proof. These two cases finish all **nonunit** sampled poles in that chart. They do not exclude a sampled unit pole at the first clock, nonsampled poles, or the separate first-adjoint-defect chart.

Use the known \(W(\rho)=0\), Gaussian moments at the three nonpole roots of \(W\), and degree 3, 4, 5 polynomial quotients plus a possible added spike at \(\rho\) for \(H_6,H_7,H_8\). In both present timings, let \(a,b\) be the two off-pole clocks in the first three positions, in chronological order. The first two donors are \(\rho,a\) in either order, and the third clock is \(b\). Thus the \(H_7\) sources have \(U=(X-\rho)(X-a)\), and both polynomial parts vanish at the two off-pole receivers, with \(V=(X-a)(X-b)\). In the quotient modulo \(W_\rho=W/[66(X-\rho)]\), \(V\) is invertible. If \(a\) were a root of \(W_\rho\), it is excluded either by the coprime \(H_6\) cubics when \(a\) is first, or by the two \(H_7\) target equations with \(a\) equal to a root of the degree-two source factor. If \(b\) were a root of \(W_\rho\), both \(H_7\) targets vanish there; treat them as two linear equations in \(a\). The determinant of these equations is coprime to \(W_\rho(b)\) over \(\mathbb Q(\rho)\), as checked by the replay.

Put \(Z_i=(\widehat{X^iU}/V)\bmod W_\rho\), \(Q_i=V Z_i\) for \(i=0,1\). Both actual \(H_7\) states vanish at the pole, so the spikes are \(-Q_i(\rho)\). Write \(\gamma=b_\rho(1-\rho)K(\rho)\) and \(\omega_\rho\) for the nonzero Gaussian mass. As in the slot-2 proof, the two literal spike conditions are
\[
 \gamma Q_i(\rho)=\omega_\rho\big(Q_i(\rho)-\widehat{X^iU}(\rho)\big).
\]
Eliminating this common \(\gamma\) gives the shared early equation.

For the independent \(H_6\) condition, write \(\mathcal D(X)=W_\rho(X)/W_\rho(\rho)\). The polynomial part of a size-six state with source \(Kp\) is \(\widehat p-\kappa\mathcal D\), where its weighted spike is \(\omega_\rho\kappa\). For the companion \(p'=(4X-1)^2-(4c_0-1)^2\), the actual second receiving value is zero.

* If the pole is at 0, both size-six states have their true first value zero. Hence \((\gamma-\omega_\rho)\kappa=\gamma\widehat p(\rho)\). With \(p'\) centered at \(\rho\), use the second receiver \(a\) to eliminate \(\kappa\), giving
\[
 \gamma\big(\widehat{p'}(a)-\widehat{p'}(\rho)\mathcal D(a)\big)=\omega_\rho\widehat{p'}(a).
\]
* If the pole is at 1, the first receiving value vanishes at \(a\), so \(\kappa \mathcal D(a)=\widehat{p'}(a)\). With \(p'\) centered at \(a\), the actual second value at the pole vanishes. Eliminating \(\kappa\) gives
\[
 \gamma\big(\widehat{p'}(\rho)\mathcal D(a)-\widehat{p'}(a)\big)=-\omega_\rho\widehat{p'}(a).
\]

Eliminate \(\gamma\) between each companion equation and both original \(H_7\) spike equations, using the common adjugate denominator for the two \(Z_i\). The resultants in \(b\) between the shared early equation and the first companion condition have degrees 20 and 24 in \(a\), respectively. After removing \(W_\rho(a)^2\) and \((a-\rho)^2\), known nonzero by the physical hypotheses, the two necessary projections have degrees 12 and 16.

The late construction is governed by the same two true root gates as in the slot-2 proof, with \(U\) as the source factor and \(V\) as the two receiving zeros. The size-seven polynomial state \(V(Z_1-b Z_0)\) gives the quadratic in \(d=c_3\). For the size-eight source with the first four original donor factors, the polynomial quotient is \(V(X-d)R_2\), its spike is minus this polynomial's value at \(\rho\), and its three true moments give the Cramer-numerator quadratic in \(e=c_4\). The same literal scalar weight relation for \(\gamma\) and \(\int N=0\) determine the sum and product of the final two off-unit clocks. The true size-ten marked gate is precisely the one in the slot-2 packet for each terminal unit placement. This reasoning tracks original receiver zeros, not interchangeable abstract stage labels.

At prime 239 the four residue poles are 61, 99, 141, 179. The two early projections retain degrees 12 and 16; their distinct field factors account for 44 and 60 residue degrees (48 and 64 counting multiplicities). At least one \(b\) equation has its full leading degree in each field. Intersecting the early equations removes four degrees per case; in each remaining field the gcd in \(b\) is linear. The first two nonpole clocks avoid 1. The physical spike mass is read from a nonzero \(Q_i(\rho)\); both \(d,e\) quadratics have unit leading terms and avoid 1 in every field. The scalar two-clock solve has unit determinant. The early unit must therefore be at 5 or 6 (the first-adjoint donor-7 identity separately forbids 7). The two actual slot-specific terminal gates have nonzero successive norms in all the remaining fields, 40 and 56 degrees respectively. The leading guards and scalar determinant make each variable integral in a prolongation of the valuation, and the norm checks prohibit any residue solution. This completes the first two sampled nonunit positions. No wider stage-bound or Lean certification is claimed.

Replay engineering check: field zero and nonzero controls are asserted, and field values are compared explicitly against zero. The arithmetic uses no truthiness of raw finite-field elements.
