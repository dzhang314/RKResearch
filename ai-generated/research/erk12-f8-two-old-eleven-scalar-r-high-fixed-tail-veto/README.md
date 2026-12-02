# Exact mixed-shape last-three veto at the rational-p root

Fix the real two-old-pair scalar geometry of the
[actual shared-r and highest-rank prefix](../erk12-f8-two-old-eleven-scalar-r-high-root),
with physical \(p=-3/20\).
The four final unshared labels may appear in any
chronological order: they are \(a_{\rm phys}\) and
the three distinct roots of the actual monic cubic.
The shared \(r\) is earlier than all four here.
This is only a fixed-fibre non-extension for
the true rank-three dense-five \(F_8\) source conditions,
not a closure of movable \(p\) or an arbitrary width-20 method.

The signed nine-nonendpoint geometry gives \(N=RP_3\).
Use the true highest coefficients \(A_1,A_\xi\) from
the pinned exact prefix. Both are live.
The allowable shape on \(N\) is now
\((A_\xi/A_1){\rm ev}_{1}-{\rm ev}_\xi\), not evaluation
at the physical endpoint alone.
As in the
[original Jacobi argument](../erk12-f8-clean-three-between-full-six-late-veto),
the actual covector after subtracting the supported spikes
has the form
\[
           F_h=\lambda Q_h+\eta_h v,\qquad
           Q_h(X)=I_Xh-Xg(X)I_1h .
\]
Here \(h\) ranges over the **true** rank-three
\(H\subset KP_3,\ K=X(X-1)\);
\(g\) is the normalized quintic Jacobi polynomial
for \(X(1-X)\,dX\).
The dimension-four \(N\) and the independent
\(YP_4\) pairing have trivial common annihilator:
a covector killing \(N\) is \(\lambda KP\) with \(P\in P_4\),
and its squared \(YP_4\) test against the continuous
definite \(X(1-X)^2\) measure forces \(P=0\).
Thus \(v\) is precisely the unique mixed dual killing
\(YP_4\) and restricting to this actual allowed shape on \(N\).
Its two exact basis duals have the physical formula
\(v_i=W_3(y_i)/(y_iQ'(y_i))\).

Let \(K_*,J,L\) be the actual final three unshared rows in
reverse chronology; the other unshared row precedes all three.
No old spike is assigned to any of these actual columns.
The true last column is zero and determines \(\eta_h\)
since all four possible last ratios \(v_L/\lambda_L\)
are outward-separated from zero.
For \(i=J,K_*\) define
\[
       V_i(h)=Q_h(x_i)
        -\frac{v_i/\lambda_i}{v_L/\lambda_L}Q_h(x_L).
\]
On \(H\) with \(h(x_J)=h(x_L)=0\), both covectors
must vanish: the only genuine later receivers of the last two
columns being tested are among \(J,L\), and the silent endpoints
contribute zero.
The space \(H\) has a nonzero intersection with
\(K(X-x_J)(X-x_L)P_1\).
Thus the two-by-two determinant of \(V_J,V_{K_*}\)
on its natural two generators is a **contact-free**
necessary condition. No canonical parameter case is
divided out in this implication.

The checker pins the real early root and recomputes
the original mixed shape from its two outward coefficients.
The independent \(4\times4\) dual solves bind both exact
evaluation directions. The six ordered \(J,L\) choices
for each third-of-last label have signs

~~~text
a_phys   -+-+-+
Q3 root1 -+----
Q3 root2 ++---+
Q3 root3 +--+-+
~~~

Every exact determinant is nonzero. Thus none of the
24 physical final orders can give ordinary order twelve
at this exact fixed mesh with the stated source hypotheses.
This claim does not follow for another scalar root or a
different source space.

## Replay

Python 3 and python-flint.
The pinned root sibling must be adjacent or supplied
via RK_R_HIGH_ROOT.

~~~sh
set -o pipefail
python3 -B late.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
