# A true scalar-six eighth in the distinct-site cubic chart

The [distinct cubic head with a released degree-five marked numerator](../dirk14-diffuse-d2-distinct-cubic-q2-seven/README.md) admits an actual separated eighth paying all seven scalar and all three marked actions. The predecessor's fixed scalar attachment is not reused. An exact degree-seven real contact and a true scalar sextic scale give fourteen well-separated live scalar sites. No old orientation, ninth, forward restoration, or full ordinary order-fourteen construction is claimed.

## Use both original scalar tests before accepting a receiver

Use the literal first two proper departures \(t,y\), their nonzero \(\Delta_t=g_t-R(t),\Delta_y=g_y-R(y)\), the affine-root quadratic \(\lambda\), and the already paid nonzero \(Q_2\) correction \(\kappa L_5\) of the predecessor. The first five chronological rows have \(g=R\); there is no repeated origin or earlier unobserved stage. At a separated new \(z\) with live \(\lambda(z)\), write \(g\) for its true height, \(\Delta=g-R(z)\), and
\[
 m_j(z,g)=\lambda(z)\frac{J(RY^j)(z)}{R(z)}\Delta
   +{\bf1}_{j=2}\kappa L_5(z)g,\qquad j=0,1,2.
\]
These are polynomials in \(z,g\). They are the original marked differences after subtracting the true scalar acts through degree five and multiplying by \(\lambda\). For example the new degree-five term contributes \(\kappa L_5g\), not \(\kappa L_5\Delta\).

The true three-column marked Vandermonde on \(t,y,z\) gives the original taps \(a_t,a_y,d\) at live departures. Define
\[
 \begin{aligned}
 U_t&=\frac{m_2-(y+z)m_1+yz\,m_0}{t-y},\\
 U_y&=\frac{m_2-(t+z)m_1+tz\,m_0}{y-t},\\
 U_z&=m_2-(t+y)m_1+ty\,m_0 .
 \end{aligned}
\]
Then \(U_t=\lambda a_t(t-z)\Delta_t\), \(U_y=\lambda a_y(y-z)\Delta_y\), and \(U_z=\lambda d(z-t)(z-y)\Delta\). The divisions only use the old paid separation. The scalar hull \(F_5\) of the first five clocks kills all five earlier scalar donors. In the true \(YF_5\) action minus \(z\) times the \(F_5\) action, the actual self also cancels. Thus the independent scalar-six-first compatibility is the following **linear** relation in the candidate height:
\[
 \frac{U_t F_5(t)}{\Delta_t}+\frac{U_yF_5(y)}{\Delta_y}
 =\lambda\,\bigl(J(YF_5)(z)-zJF_5(z)\bigr)
    +g\,\bigl(\mathcal P(YF_5)(z)-z\mathcal P(F_5)(z)\bigr).
\]
Here \(\mathcal P_6\) is the degree-five numerator calibrated on the true seven, not a new adjustable output.

Solve that relation at its live linear coefficient; then impose the original scalar \(F_5\) action with the actual three taps. The latter becomes a polynomial after clearing the live height, clock and cofactor denominators. With \(t=1/2,y=4/5\) the exact reduced numerator has factor \(z^2 F_7(z)^2\lambda(z)\) where \(F_7\) is the actual seven-clock hull. Its quotient is an irreducible degree-seven polynomial. This factorization is asserted at the selected rational head only. The root \(z\in(1.34363,1.34365)\) is simple. The script reconstructs all literal taps in the exact quotient and verifies all ten comparisons there, with guards on the scalar-first coefficient, genuine mixed row, height and clock divisions. The first five scalar taps are solved by their unchanged distinct-clock square. Neither a polar nor an unseparated discarded factor is taken as a physical row.

## Attach the actual scalar sextic

There are now seven paid distinct proper normalized sites \(y_i\), with hull \(N\). Put
\[
 \ell_i=\frac{y_i\lambda(y_i)}{g_i N'(y_i)},\qquad x_i=\eta y_i .
\]
Let \(\mu\) be the positive \(X(1-X)\) inner product from the predecessor. The unique degree-at-most-six polynomial \(D\) with \(\mu(Dp)=\sum_i\ell_i p(x_i)\) on \(P_6\) has degree at most five precisely when
\[
 \sum_i \ell_i J_6(\eta y_i)=0 .
\]
This is the original scalar equation, a sextic in \(\eta\). At live \([X^5]D\) put \(V=D/[X^5]D\), \(K=-\eta^5/[X^5]D\). Testing the Lagrange hulls of the seven known proper sites gives the exact original \(\mathcal I(x_i)g_i=Kx_i\lambda(y_i)\) for \(\Omega=X(X-1)L_7V\); the factor \(x_i\) is earned by the now **distinct** scalar origin. The signed scalar masses are \(\mathcal I/\Omega'\), and on the eleven proper marked sites off \(1,b\) the raw mark is \(KX/\Omega'\). The fourth filler is the provisional other old weight label \(b\). This proves degree-thirteen ordinary scalar quadrature and the ten cardinal \(B_2P_9\) moments exactly by interpolation.

For the selected exact seventh-degree contact, a strict sign bracket and derivative guard isolate the real scale in \((.69663,.69666)\), and five separate simple real brackets certify every root of \(V\). All fourteen sites lie in \([0,1]\), with numerical gaps greater than \(.034\), every individual scalar weight magnitude greater than \(.008\), and \(|\lambda|>.15\) on the numerical sites. The scalar order-fifteen defect is strictly positive. The actual signed rows replay all 80 original raw comparisons after this scalar attachment. Old orientation, later physical rows and the forward restores are separate.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
