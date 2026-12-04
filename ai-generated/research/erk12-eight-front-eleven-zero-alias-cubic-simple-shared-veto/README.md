# Eleven live suffix rows: the zero-alias cubic with one shared root

This continues the distinct fourteen-clock eight-row Cash–Karp inlet. There are eleven live suffix stages and no suffix helpers. Use the signed output polynomials \(u,W\), the scalar branch discrepancy \(E\), the applicable adjoint numerator \(p\), and the interpolants \(U_E,U_\Delta\) from the coprime packet. Here \(\deg u=3\), \(g=\gcd(u,W)\) is linear, and the interpolation alias is zero:
\[
 u U_E=pW .
\tag{1}
\]
Use the first adjoint if nonzero, otherwise the second, with its omitted terminal clock one. If the second is used, assume the shared root of \(u,W\) is not the omitted terminal. This packet does not treat that terminal exception, a larger common factor, or repeated clocks.

Write \(u=g u_0\), \(W=gT\), with \(u_0,T\) relatively prime. Since \(\deg p\le2\) and \(u_0\) has degree two, (1) gives \(p=\gamma u_0\) and \(U_E=\gamma T\), for a nonzero scalar \(\gamma\). At any retained clock, a zero of \(u_0\) would make \(U_E=0\) by its actual interpolation value, contrary to relative primality. Hence both old selectors at midpoint \(m\) and endpoint \(s\) are nonzero, and \(E=T/u_0\) on all retained clocks. This ratio also holds at the omitted terminal if present, by (1) and the assumption excluding the shared root there. Indeed any zero of \(u\) at an active clock is a zero of \(W\) as well, so the omitted terminal cannot be a root of \(u_0\) alone.

For an actual size-six branch discrepancy \(\Delta\) having \(\Delta(s)=0\), the same interpolation argument as in the previous packet gives \(uU_\Delta=vU_E\) identically: degree at most eleven and zeros at origin, endpoint and the at-least-ten retained active clocks. In particular \(u_0\mid v\), so write \(v=u_0 w\) with \(\deg w\le2\). If \(g\) does not divide \(T\), the identity also makes \(g\mid w\), proving an affine ratio \(\Delta/E=v/u\). Suppose, then, \(g\mid T\), and put \(S=T/g\), of degree at most six. Now \(U_\Delta=\gamma wS\) identically.

If the root \(z\) of \(g\) is a retained live clock, call it transparent for this calculation if
\[
 b_z S(z)=\frac{u_0(z)^2}{N_{11}'(z)} .
\tag{2}
\]
For a nontransparent live \(z\), the actual second- or first-adjoint reading of \(\Delta\) there differs from the analytic value at \(z\) by a nonzero constant times \(w(z)\). To see this, away from \(z\) the actual active discrepancy is \(wS/u_0\); at \(z\) it is \(v(z)/(b_z N_{11}'(z))\). The adjoint coefficient does not vanish at \(z\). Also \(S(0)=S(s)=0\) in this live-root case: \(T(0)=T(s)=0\) and neither old clock is \(z\). Set \(H(X)=X(X-m)(X-s)\); the analytic reading on the retained active grid away from \(z\) is therefore
\[
 \frac{\gamma w(X)\,[S(X)/(X(X-s))]}{(X-m)M'(X)},
\]
where \(M\) is the polynomial of the retained active grid. The numerator before division by \(X-m\) has degree at most six. The two marked sums with \(j=0,1\), by exact partial fractions, account only for the clock \(m\), the correction at \(z\), and the old-midpoint coordinate (also at \(m\)); the old-endpoint coordinate is zero for this \(\Delta\). Vandermonde then forces \(w(z)=0\). This proves \(g\mid w\) in the nontransparent live-root case.

If \(z\) is off the active grid or satisfies (2), one instead has \(b_i S(c_i)=u_0(c_i)^2/N_{11}'(c_i)\) at **every** active clock. This follows on the other active clocks by dividing \(b_i T_i=g(c_i)u_0(c_i)^2/N_{11}'(c_i)\) by \(g(c_i)\); the possible shared node is included by (2), and was assumed not omitted. Exact quadrature thus makes \(S\) orthogonal to degrees zero through five, since \(\deg u_0^2+5=9\), so \(S\) is a nonzero multiple of \(P_6\). If \(g(0)\ne0\), this contradicts \(U_E(0)=\gamma g(0)S(0)=0\). Otherwise \(g=X\); then \(U_\Delta(0)=\gamma w(0)S(0)=0\) makes \(g\mid w\).

Thus all actual endpoint-zero discrepancies are affine multiples of \(E\) on the live nodes and the old midpoint, by the interpolation identity and the nonzero selector there. The two exact zero-endpoint combinations of the size-six tree directions now force the first two suffix rows to have zero suffix taps, and give the three inconsistent affine evaluations of \(X(2X+1)/3\) as in the coprime packet. This completes the stated zero-alias common-factor cell.
