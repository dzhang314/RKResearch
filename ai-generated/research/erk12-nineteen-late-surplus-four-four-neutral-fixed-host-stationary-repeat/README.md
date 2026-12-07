# Exclusion of a stationary offhost repeat with three conforming models

**Theorem.** In the neutral positive fixed-host real width-19 ERK12 chart, suppose the compulsory repeat \(\tau=2c_3\) is offhost. There cannot be three distinct nonrepeat active offhost model labels before physical12 whose actual cubic profile and its actual advance both vanish, where the profile is the positive scalar profile \(\mathbf g\) of the [forward cubic theorem](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-forward-cubic/README.md). In particular, original physical3, 6 and7 cannot all be distinct active offhost models. This is an exclusion in the remaining first10/11 chronology, not a complete exclusion of it. The unrestricted real stage interval remains 19–20.

## 1. The actual four-model hull has known evaluations at fixed P-roots

Normalize forward clocks by the first positive honest Q-score \(a>0\). Write \(s=c_3/a,\ T=2s,\ p(Y)=P(aY)/a^3\) with monic P, and let \(W_3\ne0\) be the corresponding normalized actual pure w-read at physical3. Thus \(p\) has degree three with roots the three proper fixed P-scores. At a nonrepeat conforming model \(Y\), the equality of the cubic profile and its actual w-read says
\[
               H(Y)=0,\qquad
               H(Y)=s^3 p(Y)-W_3Y^2(T-Y).
\]
Here \(s\ne0,\ p(0)\ne0\), so H is not the zero polynomial. Because it has three distinct actual model roots, its degree is exactly three. The active offhost repeat itself is a different model with label T and \(p(T)\ne0\). The [forward cubic theorem](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-forward-cubic/README.md) gives the stationary relation
\[
                  E(s)=20s^3+8p_2s^2+3p_1s+p_0=0,
\]
where \(p(Y)=Y^3+p_2Y^2+p_1Y+p_0\).

There are exactly five offhost active models before physical12, by the [fixed-host structure theorem](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-structure/README.md). The three conforming models and active repeat under consideration need not be before the first positive score, but are before12 in the uses of this theorem. Indeed the theorem is restricted to three conforming model labels among these five early models. (The conclusion about physical3,6,7 is automatic since they are early.) Let the monic early five-model hull be \(M_5(Y)\). Since the four specified model labels are distinct and among its roots, for some nonzero constant L and monic linear U,
\[
                    L M_5(Y)=(Y-T) H(Y) U(Y).
\]
At each proper fixed P-root \(Y_i\) we have
\[
                   (Y_i-T) H(Y_i)=W_3 Y_i^2(Y_i-T)^2.
\]
The possibly unknown common factor \(W_3/L\) is nonzero and cancels from all pool-equality tests. Neither \(W_3\) nor the remaining fifth model root must be algebraic. This is why stationarity gives a finite obstruction without determining the free host amplitudes.

## 2. The three fixed P-pools contradict stationarity

Use the three genuine P-score h-pool equalities in §4 of the [ninth offhost-repeat proof](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-fullrank-ninth-offhost-complete/README.md). This part of that proof uses only the fixed-host suffix geometry and the actual all-eleven-pool Vandermonde identity, not the assumption that the first score was physical9. Write \(\rho_i\) for the three proper P-reflections, \(\mathcal P(X)=\prod_i(X-\rho_i)\), \(h_0=1-\kappa\), and \(Y_i=(1-\rho_i)/a\). There are eleven distinct active pool labels. At a P-label the affine factor \(\delta\) cancels with the actual calibrated h-pool ratio; the other special raw label \(z_*\) is the known root of the fixed tail quadratic from the structure theorem. The three pool reads have the necessary equality
\[
 C_i(z_*)\, U(Y_i)=\text{one common constant}\quad(i=0,1,2),
\]
where, after cancellation of the nonzero common factor above,
\[
 C_i(Z)=\omega_{1-\rho_i}\rho_i^2(\rho_i-h_0)^2
              \mathcal P'(\rho_i)(\rho_i-Z)Y_i^2(Y_i-2s)^2 .
\]
The coefficient vector of the monic linear U is nonzero. Consequently the quadratic at most
\[
 G(Z)=\det[C_0(Z)Y_0^k-C_j(Z)Y_j^k]_{j=1,2;\ k=0,1}
\]
must vanish at the actual \(z_*\).

Explicitly, if the fixed tail quadratic is \(Z_2(Z)=A_2Z^2+B_2Z+C_2\), reduce G modulo \(Z_2\) to \(r_0+r_1 Z\). The necessary simultaneous-root identity is
\[
                 A_2r_0^2-B_2r_0r_1+C_2r_1^2=0.
\]
This remains necessary when the reduced linear coefficient is zero. It involves only the fixed nodes and s, not any free tableau coefficient. We now show that this identity cannot hold at any actual stationary s.

## 3. Complete exact characteristic-zero certificate

Prime 283 splits the fixed proper quintic into the five distinct residues \(69,106,142,178,215\), with neither 0 nor 1 in this set and unit original leader 132. The five fixed nodes are therefore integral at places over 283 and have these distinct residues. Iterate all twenty ordered pairs of distinct proper labels \((a,\kappa)\); their complement determines all three P-scores uniquely. All fixed weight denominators are units: the weights are the integral of the degree-six scalar cardinal polynomials on the seven fixed labels, using only the distinct differences and positive integers at most seven.

For each fixed pair form the stationary cubic E with leader 20 and the fixed tail quadratic \(Z_2\). All twenty tail leaders are units, product 239 modulo 283. Form the determinant G using its pair expansion
\[
 G=C_0C_1(Y_1-Y_0)+C_0C_2(Y_0-Y_2)+C_1C_2(Y_2-Y_1).
\]
The coefficients of the \(C_i\) have degree two at most in s, so G has degree at most four in s; the necessary simultaneous-root polynomial has degree at most eight. The attached exact checker forms this polynomial, with all divisions only by fixed units, and takes its multiplication determinant in the entire three-dimensional algebra \(\mathbb F_{283}[S]/(E)\). All twenty determinants are nonzero, product 170. The checker also verifies the monic gcd is one in each case, so no irreducibility or simple-root assertion about E is needed.

At any characteristic-zero actual tableau, the particular fixed pair is among this complete set of residue pairs. The actual s and \(z_*\) are algebraic and integral after extension of a good place (respectively the cubic and quadratic with unit leaders); thus the necessary simultaneous-root polynomial would reduce to zero at a root of E. This contradicts the exact unit multiplication determinant. The proof includes both physical assignments of the active and silent repeat peers and all actual fixed embeddings. A possible common nonzero scaling factor of H was cancelled before reduction, so no integrality of arbitrary raw amplitudes has been assumed.

This gives a genuine chronology exclusion for configurations with three conforming early models and an offhost repeat. It is not a native Lean theorem, and the unrestricted real interval is still 19–20.
