# Exact fixed-fibre terminal obstruction after the live-u sixth

Keep the exact scalar geometry and true \(p_1,s,p_2,u,t,r,v\)
roles of the
[literal 20-stage order-eleven tableau](../erk12-f8-two-old-eleven-scalar-live-u-eleven).
The three remaining nonendpoint labels may follow in any
of their six chronological orders. The signed old pairs,
both silent endpoints and literal dense-five forward contacts
are the same; later causal taps need not be those of the
positive order-eleven tableau. This is a fixed-fibre
order-twelve non-extension, not a veto for a movable mesh or
other order-twelve architectures.

The original highest read removes the actual supported \(p,t,r\)
spikes, not the new sixth column. The real allowable shape on
\(N_{\rm pay}=RP_3\) is proportional to
\((A_u/A_1){\rm ev}_1-{\rm ev}_{xu}\), both factors live.
Here the old-action zero is **at an actual live scalar node**,
not removed from the mesh. The mixed \(X=1-Y\) test and
literal highest pure row continue to apply on this boundary
by the [live-u rank proof](../erk12-f8-two-old-eleven-scalar-live-u-fixed);
no ratio at \(B(u)\) is taken.

Use the
[contact-free high identity](../erk12-f8-two-old-eleven-scalar-r-high-fixed-tail-veto)
from the true one-large-child order-twelve source expansion.
Continuous Fubini pairs degrees through eleven, and the
nondegenerate continuous Gram for \(X(1-X)^2\) justifies the
dual even though the actual discrete mesh has signed weights.
For the true dimension-three forward size-six space
\(H\subset KP_3\), \(K=X(X-1)\), the spike-subtracted
covector must equal \(\lambda Q_h+\eta_h d\), with
\[
  Q_h(X)=I_Xh-XG_5(X)I_1h,\qquad
  G_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Here \(d\) is the unique dual annihilating \(YP_4\) and
restricting to the above shape on \(N_{\rm pay}\).
The verifier reconstructs it from four actual moments, with
\[
 d_i=\frac{W_3(y_i)}{y_iQ'(y_i)},\quad
 Q(Y)=\prod_{i\ {\rm nonendpoint}}(Y-y_i),\quad
 \sigma_i=d_i/\lambda_i .
\]
The actual outgoing coefficients of the last three labels
\(K_*,J,L\) have no supported spikes, since they are all
unshared after the sixth. All three possible last \(\sigma_L\)
are strictly separated from zero, so the zero last column
determines \(\eta_h\).
Let \(V_i=Q_\bullet(x_i)-(\sigma_i/\sigma_L)Q_\bullet(x_L)\).
If \(h\in H\) vanishes at \(x_J,x_L\), the physical original
chronology forces \(V_J(h)=V_{K_*}(h)=0\). There is a
nonzero such polynomial, since \(H\) meets
\(K(X-x_J)(X-x_L)P_1\) nontrivially.
Consequently the determinant
\[
  \sigma_L\det(Q_J,Q_{K_*})
   -\sigma_{K_*}\det(Q_J,Q_L)
   -\sigma_J\det(Q_L,Q_{K_*})
\]
on those two polynomial generators must vanish.
The last three scalar sites are distinct from \(xu\), the
endpoints and all supported labels; there is no silent
inserted final observation that could alter the argument.
The determinant uses the true physical \(x_i=1-y_i\) and
has only nonzero guards in its construction.

All six actual ordered determinants are separated from zero,
with signs \(+,-,+,-,+,-\) in lexicographic order on the
three remaining increasing \(W\) roots. No canonical forward
parameter is selected by this necessity. The preceding exact
order-eleven witness remains valid. This fixed-fibre result
does not address the continuation varying \(u\) or the weak
head \(H\) rank cases outside the stated family.

## Replay

Python 3 and python-flint. Set RK_LIVE_U_ELEVEN to the pinned
positive witness directory if it is not an adjacent sibling.

~~~sh
set -o pipefail
python3 -B late.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
