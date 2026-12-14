# Scalar homogeneous ERK6: a terminal origin cannot follow a singleton

**Theorem.** In a six-stage explicit tableau of scalar homogeneous order six over an ordered field with four clocks and two doubles, a terminal origin cannot have a penultimate singleton. The clocks would be \((0,\operatorname{perm}(x,x,d),a,0)\), with \(a,d\) the distinct nonzero singletons. No clock-1 assumption is made.

Use the pair-path invariant of the two-double notes: \(W_{ij}\) aggregates \(b_\ell a_{\ell j}\) over unordered clock pairs, and \(m_i\) is the quadrature mass at clock \(i\). For \(y+z=S,\ yz=T\) in the general four-clock formulas, take \(y=a,z=d\). Thus \(d=S-a\) and \(a^2-Sa+T=0\). As \(r_5=0\) at the singleton, \((B_1)_5=(1-a)b_5\ne0\). Its simple-pole tail has root \(-a/(1-a)\). With \(E(z)=(1-xz)^2(1-dz)\), the already established one-pole polynomial \(Q_a(u)\) must vanish there. The exact resultant of \(\Delta(1-a)^4\,720Q_a(-a/(1-a))\) with \(5\Delta(a^2-Sa+T)\) in \(a\) is
\[
 -5\Delta^2(15x^2-20x+6)P_2(x)P_{10}(x),
\]
where
\[
\begin{split}
 P_2(x)&=25x^2-30x+6,\\
 P_{10}(x)&=270000x^{10}-900000x^9+990000x^8-102000x^7-676100x^6
       +614300x^5-224360x^4+21810x^3+9090x^2-2862x+243 .
\end{split}
\]
The other factors are nonzero by quadrature and distinct nonzero clocks. The polynomials \(P_2,P_{10}\) are irreducible modulo 7 and 29 respectively. In each corresponding characteristic-zero field \(\mathbb Q[x]/P_j\), the cleared tail equation reduces to a linear equation for \(a\) modulo \(a^2-Sa+T\). Its leading coefficient is a unit at the chosen prime, as checked below. We can therefore recover all clocks in that field.

## Use the same two mixed coefficients after normalizing the two repeated fibers

Apply the [equal-clock affine similarity](../ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md#equal-clock-similarity-for-explicit-affine-rungekutta-tests) to set \(b_6=1\) on the origin fiber and the early \(x\)-to-\(x\) tap to 1. The tap is adjacent when \(d\) is stage 2 or 4 and is nonzero in all cases, because its product with the later \(x\)-row weight is \(W_{xx}\ne0\), checked in both fields. This makes the later early \(x\)-row weight \(W_{xx}\). All other weights follow by the known quadrature masses. Put \(k=1-a,\ U=W_{ax},V=W_{ad},R=W_{dx}\) and \(G=a_{32},H=a_{43},J=a_{42}\).
At the singleton pole the normalized stage-5 polynomial is
\[
 Y_5(u)=\frac{(1+u)Q_a(u)}{Q_a(0)(1+ku/a)},\qquad f_3=[u^3]Y_5(u).
\]
When \(d\) is stage 4, \(G=1,H=(720kVx)^{-1},J=R/m_d-H\) by the pair weights and the tall path. When \(d\) is stage 2, \(H=1,J=(R-(m_x-W_{xx})G)/W_{xx}\); comparing the incoming cubic coefficient after using the tall path gives the quadratic in \(G\)
\[
 U c G^2+(\gamma n_1-m_a(a-x)f_3)G+\gamma n_0=0,
 \quad c=\frac d{a(a-d)},\quad\gamma=\frac1{720kd},\quad
 n_0=\frac{R c}{W_{xx}}+\frac{x}{a(a-x)},\quad n_1=-\frac{m_x c}{W_{xx}}+\frac{c}{a-x}.
\]
When \(d\) is stage 3, \(J=1,H=(R-m_d G)/W_{xx}\), and the same comparison gives the cubic in \(G\)
\[
 \left(\frac{V c G}{a-d}-m_a f_3\right)HG
 +\frac{\gamma}{a-x}\left(c+\frac{H(d/a+G c)}{a-d}\right)=0,
 \qquad c=\frac{x}{a(a-x)},\quad \gamma=\frac1{720kx}.
\]
For these two comparisons, expand the incoming stage polynomials recursively as \(Y_i=1+\sum_{j<i}a_{ij}uY_j/(a-c_j)\); the leading path gives \(b_5a_{54}=1/(720kHGa_{21})\). The polynomials in \(G\) have unit leading coefficients under the chosen reductions, so one can work in their monic quotient algebras without assuming they are irreducible.

In all placements, once \(G,H,J\) are specified in this way the first four rows follow from the clocks. The four stage polynomials \(uY_i/(a-c_i)\), \(1\le i\le4\), have consecutive degrees 1 through 4 with nonzero leading coefficients. Solve descending by degree for the four taps of row 5 using \(Y_5-1\). The adjoint row \(B_1=B_0(I-C)+r\) determines row 6 from the first five rows: \(r_1=1,r_6=-1,r_5=r_{\mathrm{stage}(d)}=0\), and the two early \(x\)-entries of \(r\) are opposite, leaving a single parameter. For each \(j=1,2\), the scalar coefficient of \(X_0^2X_j\) is
\[
 B_0\bigl(A^2 C^j + A C^j A + C^j A^2\bigr)\mathbf1=1/[2(j+1)] .
\]
These coefficients are affine in the residual parameter, since a path uses the terminal stage at most once. The first fixes the parameter (its slope is a unit); the residual in the second is a unit for each placement of \(d\) modulo 7 in the \(P_2\) tower and modulo 29 in the \(P_{10}\) tower. The companion checker uses these exact two coefficients only, tests every inverse used by the finite-algebra calculation, and replays the tail resultant. Nonzero reduced determinants of multiplication certify these units in characteristic zero, so a real tableau satisfying the equations is impossible.

The [companion script](terminal-origin-check.py) reuses the exact pair-moment and finite-field helpers from the consecutive-repeat checker. Running it gives the six nonzero residual certificates. This is an exclusion of one chronological branch, not a global width-six claim.
