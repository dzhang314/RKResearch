# A third unshared sensor gives a new exact width-20 F8 receiving geometry

This is a different physical ordering from the
[two-shared-reader exact prefix](../erk12-f8-clean-moving-two-shared-root).
Move one genuinely unshared live scalar row \(w\) before the second
cubic-clean \(p\) twin, and use the chronology
\[
                  p_1,\ s,\ u,\ w,\ p_2,\ t,\ r,\ a,\ b .
\]
The old signed pairs are still at \(0,a,b\);
\(a,b\) now are the two final live scalar receivers.
The old pairs exist before this displayed schedule, and the separate
scalar rows at \(a,b\) occur after \(r\).
Keep the real dense-five F8 head and both silent scalar endpoints.
This moves an existing scalar row rather than adding one:
there are eleven scalar rows on ten distinct live clocks.
The literal folding pattern is unchanged. In the raw reverse matrix
the actual normalized scalar column at each of \(0,a,b\) is added
to its matching positive old column and subtracted from the negative
one, with both older old columns already present. This makes the
normalized negative-old column and scalar column identical as in
the [original two-between construction](../erk12-f8-two-between-clean-eleven).
The construction leaves every row strictly causal and both silent
endpoint identities remain available. Thus the original physical
allocation has \(8+6+11-3-2=20\) rows if all required debts are paid.
This is an exact **reduction and nondegenerate control** only, not a
fully attached tableau or a solved early-order-12 system.

## Live cofactor frames and true highest release

Use local \(p=1\), with original physical reverse clock \(y/\tau\).
At each of the first six distinct labels write \(g_i\) for the true
physical barycentric numerator of the scalar weight.
The independent-action frame has
\[
               g_i d_i = \kappa(\tau-y_i),\qquad
               g_i P_i = A+B y_i .
\]
The true \(s\) row has no earlier unshared taps, so
\(d_s=I(s)\) and \(P_s=P(s)\), with
\(I(y)=y^3/3-y^2/2\), \(P(y)=y^2/2-y^4/4\).
The genuine \(u\gets s\) coefficient is fixed by \(d_u\) and
then gives \(P_u\), fixing \(A,B\) on the two actual sites.
Let \(D(y)=y(y-1)\) and \(G(y)=y^3-y\).
For any row whose later disclosed taps are fixed, its true
\(s,u\) coefficients are obtained from the \(D,G\) reads:
\[
 \begin{split}
  \Gamma_sD(s)+\Gamma_uD(u)&=I(y)-d_y-\sum_{\rm other}\Gamma_jD(y_j),\\
  \Gamma_sG(s)+\Gamma_uG(u)&=P_y-P(y)-\sum_{\rm other}\Gamma_jG(y_j).
 \end{split}
\]
The determinant \(D(s)D(u)(u-s)\) is live.
At \(p\) the new pooled \(p\gets w\) tap \(\epsilon\) comes only
from actual \(p_2\), not from either a future or a nominal edge.
The same solve gives \(g(\epsilon),k(\epsilon)\) affine.

Write \(\omega_i=[d_iQ_3'(y_i)]^{-1}\),
\(Q_3(Y)=(Y-1)(Y-s)(Y-u)\), and \(M_j=\sum_i\omega_i y_i^j\)
on \(p,s,u\).
Let \((\delta_s,\delta_u,\delta_w)
=(\omega_p g+\omega_u\Gamma_{u,s},\omega_p k,\omega_p\epsilon)\)
and \(h=M_2/2-\sum_{j=s,u,w}\delta_j y_j\).
These are the actual highest weighted tap coefficients and the
physical earlier clean-\(p_1\) coefficient, as in the
[true early primitive](../erk12-f8-clean-moving-ranktwo-prefix).
The two old-action highest tests are
\[
           \sum\delta_j P_j+h/4=0,\qquad
           \sum\delta_j d_j-h/6=0 .
\]
The actual fourth-power input additionally requires
\(M_5/5-\sum\delta_j y_j^4-h=0\).
This last row is affine in \(\epsilon\) with exact nonzero slope
\[
                      -\omega_p D(w)(w-s)(w-u).
\]
Indeed the \(D,G\) solves obligate the derivative of the tap vector
to kill \(D\) and \(YD=G-D\) on \(s,u,w\).
Now \(Y-Y^4=-D(Y)(Y^2+Y+1)\).
Subtract the line interpolating \(Y^2\) at \(s,u\); only the
actual \(w\) coefficient of the derivative survives.
Thus the fourth-power row fixes \(\epsilon\) before fitting;
no dependence on a nominal independent \(\Gamma_{p_1,w}\) is allowed.
The other two true equations must still be imposed.

## Actual receiving equations and genuine two-direction r gate

For a true \(\ker\chi\) source, subtract the unique
\(\alpha D+\beta G\) matching its discrepancies at \(s,u\).
The results are the same two permanent \(Z,H\) of the
[previous exact reduction](../erk12-f8-clean-moving-quadratic-next).
For \(Z=Y(Y-1)(Y-s)(Y-u)\) the old contribution is zero.
For the cubic \(H\), its old contribution is
\(\Phi_i=(d_p+1/6)P_i-(P_p-1/4)d_i\).
Write \(B_j(U)=g_j J U(y_j)-R_U(y_j)\), where \(JU\) is the
zero-origin integral and \(R_U\) is the degree-two interpolant
of \(g_i JU(y_i)\) at \(p,s,u\).
Set
\[
        \Xi_i(Z)=Z(y_i),\qquad
        \Xi_i(H)=H(y_i)-\Phi_i .
\]
The original weighted affine dirty and pure terms cancel in
the interpolation. The new \(w\) tap at pooled \(p\) contributes
\(g_p\ell_p(y_j)\epsilon\Xi_w(U)\) to that interpolation.
The **actual** condition at \(j=w,t,r\) is therefore
\[
 B_j(U)
   = [g_j\Gamma_{j,w}-g_p\ell_p(y_j)\epsilon]\Xi_w(U)
                     +g_j\Gamma_{j,t}\Xi_t(U) .
\]
There is no own \(w\) coefficient at \(w\) and no \(t\) coefficient
there or at \(t\). Thus \(w\) pays **two** original equations;
\(t\) pays one compatibility after its actual \(w\) tap is solved
via the guarded \(Z(w)\ne0\).
At \(r\) the true earlier \((w,t)\) coefficients are independent
whenever
\[
                     Z(w)\Xi_t(H)-\Xi_w(H)Z(t)\ne0 .
\]
This latter determinant is for the original tap responses after
the \(s,u\) compensation, not a parameter count.
The additional absent-\(r\) kernel direction remains in the
\(D,G\) span. No later forward high equation is implied.

For six chosen physical clocks \(p,s,u,w,t,r\), the final two
are obtained by a two-by-two moment solve. If
\(N_8(X)=X(X-1)\prod_{y=p,s,u,w,t,r}(X-y)\) and
\(M_j=\int_0^1 X^j N_8(X)\,dX\), the monic quadratic \(Q_2\)
requires \(\int N_8Q_2=\int XN_8Q_2=0\).
The exact pivot \(M_0M_2-M_1^2\) and the real two-root,
distinctness and liveness guards must be checked individually;
there is no positive measure shortcut for that signed \(N_8\).
The untouched lower system has the two highest old-action
equations, two actual \(w\) reads and one actual \(t\) compatibility.
Counting five equations on six mesh coordinates is not a
claim that their real zero set is nonempty or regular.

## Independent exact control and replay

A signed-eligible real test geometry uses the six original
physical clocks \((1/5,13/100,2/5,1/25,29/50,3/10)\).
The two remaining clocks are distinct quadratic real numbers.
The verifier checks the exact nodal moments and ten live
scalar masses. In the real quadratic field it reconstructs
the original low causal taps, pays the 18 low raw moments
and all 12 original dirty and pure action readings,
and compares all six raw \(w,t,r\) residuals with the derived
equations exactly. The new pooled earlier tap and both genuine
\(r\) directions are nonzero. This control is **not** a zero
of the five coupled gates, nor claimed to possess any
complete ordinary RK order.

Python 3 and SymPy; no other packet is needed to replay.

~~~sh
set -o pipefail
{ python3 -B pivot.py && SYMPY_GROUND_TYPES=flint python3 -B audit.py; } | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
