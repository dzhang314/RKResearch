# The strict ordinary core and its fourth-clock obstruction

This is the scalar core after the actual row/column and rank-one
reductions above. Its chronological distinct clock list starts
\(0,r,u,z,\ldots\) with nonzero proper labels. The literal scalar
action is \(A f=Jf+hT(f)\) on \(P_5\), \(T1=TX=0,TX^2=1,
TX^3=3r/2,\ \deg TX^4\le1,\ \deg TX^5\le2\).
The two marked reads are \(A h=h Q_0,A(Xh)=h Q_1\)
with degrees one, two. The following arithmetic identities
are replayed in core.py including both real singular fields.

The first proper is trapezoidal, \(h_r=r^3/6\). At \(u\),
the scalar cubic equation on the hull of \(0,r,u\)
gives \(h_u=u^3(u-2r)/[6(r-2u)]\).
At \(r=2u\) the **undivided** equation has nonzero primitive,
so this pole cannot solve it. If \(h_u=0\), the true \(h\)
read kills the earlier \(r\) tap and the scalar \(X,X^2\)
endpoint conditions conflict. Hence \(2r-u\ne0\) too.
The actual rows fix \(TX^4,Q_0\) affinely.

Put \(M_3=X(X-r)(X-u)\), \(P_2\) the height interpolant,
\(S=TM_3,\ S_1=T(XM_3),\ D=S_1-XS,\ N=J^2M_3\),
and \(U=Q_0-T(P_2)\). At a third proper \(z\), the two true
scalar hull equations give \(D h_z=N\), and
\(d M_3=JM_3+h_z S\) for the actual diagonal \(d\).
The self-only marked surplus gives
\(h_z U-JP_2=d(h_z-P_2)\).
When \(D\ne0\), after eliminating \(d,h_z\) the cleared
numerator divided by \(X^2 M_3^2\) is
\[
 -[X(r^2-4ru+u^2)+ru(r+u)]^2/
                [200(r-2u)(2r-u)^2].
\]
Consequently \(z=-ru(r+u)/(r^2-4ru+u^2)\), the actual
diagonal is zero, and the amplitude is the continued
rational value checked in core.py. In the polar case
\(D=N=0\) the coefficient resultant has only extra
factors \(2r-5u,\ 5r-2u,\ r^2-3ru+u^2\).
The first two give forbidden \(r,u\); the last gives
\(z=r+u\), the same continued clock. The actual
undivided marked difference there is exactly
\(-[JM_3+h_z S]^2/(M_3 S)\) on the two quadratic
ratio fields, with \(S=(r-2u)/2\ne0\).
This gives the same zero diagonal and amplitude.
If \(h_z=0\), the two marked reads annihilate both
earlier live taps and again give impossible scalar
endpoint exactness. Thus no interpolation loses rank.

Now take \(M=X(X-r)(X-u)(X-z)\) and the actual cubic
height interpolant \(P\); calibrate \(TX^5,Q_1\) by the
three live proper samples. With \(U=Q_0-T(P),S=TM\), the
actual \(h\) read gives \(JP=PU-\beta M\).
The replay gives
\[
 \beta=-ru(r+u)(r^2-ru+u^2)/
       [8(r-2u)^2(2r-u)(r^2-4ru+u^2)]\ne0,
\]
by previous separations and real positivity of the
quadratic \(r^2-ru+u^2\). Define
\(R_2=XU-(Q_1-T(XP))\).
The three prior proper reads and degree two give
\((1+U')R_2=U^2+\beta S\) by integrating \(JP=PU-\beta M\).

At a new separated clock \(t\), set \(n=(h_t-P(t))/M(t)\)
and \(G=(JM+h_t S)(t)\). Centering the actual second
marked read by \(t\) and using the actual scalar hull
read gives \(J^2P(t)=h_tR_2(t)\), while the unpadded
read gives \(h_tU(t)-JP(t)=nG\).
Integrate the primitive division once:
\((1+U')J^2P=U JP-\beta JM\).
Combining with the prior identity yields
\((nU+\beta)G=0\), and the unpadded read gives
\(nG=(nU+\beta)M(t)\). Thus \(nU+\beta=0\), so
\(n,U(t)\ne0,\ G=0,\ h_t=JP(t)/U(t)\).
The scalar hull now requires the zero of the exact
paid quotient
\[
       \frac{U JM+(JP)S}{M}
      =\frac{X[X(r^2-4ru+u^2)+ru(r+u)]}
                   {10(r-2u)(2r-u)} .
\]
Its only roots are zero and \(z\), neither admissible.
The same quotient is used by the delayed flat pseudo row.
