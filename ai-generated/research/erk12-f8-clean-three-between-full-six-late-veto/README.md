# Contact-free high obstruction at the exact full-six third-sensor mesh

Keep the scalar mesh and physical \(p_1,s,u,w,p_2,t\) roles of the
[strict six-gate real prefix](../erk12-f8-clean-three-between-full-six).
Allow any of the three remaining physical nonendpoint labels to
be the final shared old \(r\), with either order \(J,L\) of the two
final unshared reverse rows. The signed-old pair and endpoint folds
are as in the actual third-sensor chart.
This is a fixed-mesh order-twelve **non-extension**, not a veto
of other exact six-gate roots or arbitrary real width twenty.
Its stronger three-column check does not select a forward contact
parameter.

## Actual high shape and the real shared column

Use the same original independent cubic-action high argument as
in the [fixed two-reader high proof](../erk12-f8-clean-moving-two-shared-late-veto).
In particular the true paired physical mixed leaf is \(X=1-Y\).
There are two exposed independent old cubic actions.
The two pure clock aliases give actual spikes at \(p,t,r\)
on \(YP_4\), not spikes at the interleaved sensors.
On \(N=RP_2=(\lambda KP_4)^\perp\), the spike-subtracted
actual weighted outgoing covector \(F_h\) is proportional to
evaluation at the **physical** \(Y=1\).
Here \(K=X(X-1)\), \(h\) ranges over the real size-six
source space \(H\subset KP_3\) of dimension three, and
\(R_i=[\lambda_i K(1-y_i)Q'(y_i)]^{-1}\).
The original rooted timing uses size \(6+5+1=12\) and the
true \(KP_4\) parent cancellations. No separate \(N\)
membership of the latent is assumed in the mixed value error.

As in that proof, exact continuous Fubini through degree eleven
and the positive continuous Jacobi Gram give
\[
                     F_h=\lambda Q_h+\eta_h v,
 \qquad Q_h(X)=I_Xh-Xg(X)I_1h ,
\]
where \(g\) is the normalized Jacobi quintic for \(X(1-X)\),
and \(v\) kills \(YP_4\) and restricts on \(N\) to evaluation
at 1. The proof and the actual solve for \(v\) permit signed
discrete masses and exterior nodes.

For the two unshared columns \(J,L\), \(F_h\) is immediately
the weighted actual outgoing tap. This is also true at the
**shared** \(r\), but needs its real old column. If \(q_r\) is the
literal \(r\)-cardinal of the cubic decoder on \(0,p,t,r\),
the original physical row coefficient there is
\[
             B_i[r]=I_{y_i}q_r+\Theta_i(e_r)
                           -\sum_j\Gamma_{ij}q_r(y_j).
\]
The actual old cubic rank is six, precisely the subspace
where the two early \(p\) coordinates agree, so \(e_r\) lies
in the real cubic span. Therefore the true \(\Theta(e_r)\)
lies in the paid \(RP_1\), and its \(h\)-weighted sum vanishes.
Summing the displayed literal column identity gives
\(-\mathcal E_h(q_r)\).
Since \(q_r\) is zero at \(p,t\) and equals 1 at \(r\),
this is exactly the negative \(r\) spike.
There was no unshared \(r\) column in \(C_h\),
so \(F_h(r)=-\mathcal E_h(q_r)\) is indeed the actual weighted
outgoing coefficient. It is not declared silent at the
earlier shared row.

## Contact-free necessary determinant

At last \(L\) this true outgoing coefficient is zero, fixing
\(\eta_h\), with \(v_L/\lambda_L\ne0\) checked.
Define the physical covectors
\[
 V_i(h)=Q_h(x_i)-
        \frac{v_i/\lambda_i}{v_L/\lambda_L}Q_h(x_L).
\]
If \(h(x_J)=h(x_L)=0\), then the original chronological
support forces both \(V_J(h)=0\) and \(V_r(h)=0\).
Indeed the real column \(J\) can be received only by \(L\),
and the real column \(r\) only by \(J,L\) among the live
subsequent rows. The silent physical endpoints contribute zero.

The dimension-three \(H\subset KP_3\) has at least a line
in the two-dimensional subspace
\[
                  K(X-x_J)(X-x_L)P_1 .
\]
Hence the determinant of \(V_J,V_r\) on its two standard
polynomial generators **must vanish**, independently of the
actual defining contact of \(H\). The conclusion applies to
any rank-three \(H\) with the same exact source and parent
hypotheses; it asserts no wider forward-family classification.
All six determinants are rigorously nonzero in the fixed
mesh's outward box, in lexicographic order of \((r,J,L)\)
on its recorded three remaining labels:
\[
                              -,+,-,-,+,+ .
\]
The code also independently evaluates the two original
canonical \(F_8\) contact polynomials of degrees eight and
nine at every possible ordered \(J,L\); all six Sylvesters
are nonzero after only the forbidden contact factors are
removed. This separate check is not used to assume a
parameter limit in the contact-free argument.

## Replay

Python 3, SymPy, python-flint. The six-gate prefix is hash-pinned
and either adjacent or supplied through RK_FULL_SIX_PACKET.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B late.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
