# Moving the old truthful horizon earlier: exact high masks and all placements on the fixed fibre

Keep the distinct live scaled-old geometry of the
[20-stage ordinary-eleven ingress](../erk12-twenty-f8-movable-old-ingress/README.md).
The old truthful nonendpoint \(r\) need not be last in reverse
chronology. We give a single set of exact late scalar gates retuned
for its actual physical position, and check every possible ordering
of the four remaining scalar labels on that ingress's exact fibre.
No ordinary-twelve tableau or upper-bound improvement is claimed.

## Exact late masks that move with the physical \(r\) column

Use the same true \(S_r=Y^2(Y-r)^2\) old plane, with first reverse
nonendpoint \(l=u\ne r\), \(V=\langle S_r,[S_r(Y)(Y-l)]'\rangle\).
Its actual fourth/prefixed span, \(\delta|_V\) and paired parent
condition are those of the literal ingress derivation. We do not
move the spike by relabeling an old rooted profile.

Let \(q,p,s\) be the third-last, penultimate and last physical
primal clocks in reverse chronology, and \(x_* = 1-r\). The required
true old adjoint is
\[
 K_h(i)=\xi_h x_i G(y_i)+\eta_h\mathbf1_{y_i=r},
 \qquad g\xi_h+k\eta_h=I_1h,\quad
 k=\frac{\lambda_r}{u_1}
             \left(G(r)-G(l)\frac{I_r S_r}{I_l S_r}\right).
\]
Here \(g=G(1)\), \(u_1\) is the nonzero actual scalar sum, and
\(G\) is odd under \(X\mapsto1-X\).
If \(s=x_*\) (old truthful \(r\) last), its actual zero last column
sets \(\eta_h=-I_s h-\xi_h sG(r)\), and on the regular branch
\[
                  \xi_h=\frac{I_1h+k I_sh}{g-k sG(r)} .
\]
The guard \(g-k sG(r)\ne0\) is retained in this formula.
If \(s\ne x_*\), the actual last column instead sets
\(\xi_h=I_s h/[sG(s)]\).
If also \(k=0\), the paired condition gives the forbidden pure last
primitive \(I_s h=(sG(s)/g)I_1h\) on all \(H\) from the
[old endpoint-release calculation](../erk12-twenty-f8-dense-five-old-endpoint-release/README.md#actual-last-pure-primitive-fails).
Otherwise \(\eta_h=(I_1h-g\xi_h)/k\). In particular, if \(r=t\)
were the second nonendpoint, its true second equation would give
\(G(l)I_r S_r=G(r)I_l S_r\), so \(k=0\); that placement cannot
close. We do not divide by \(k\) on a possible singular last-\(r\)
branch; the fixed fibre below is away from that issue.

For either regular branch let, at each of the next actual columns,
\[
 Q_x(h)=\frac{I_xh+\eta_h\mathbf1_{x=x_*}}{xG(x)}-\xi_h .
\]
The penultimate \(p\) column can read only the true \(h(s)\)
among interior receivers, so \(Q_p\) must vanish on
\(H\cap\{h(s)=0\}\). The third-last \(q\) column can read only
\(h(p),h(s)\), so \(Q_q\) must vanish on
\(H\cap\{h(p)=h(s)=0\}\).
The sign of the \(r\)-spike in \(Q_x\) follows directly from
\(C_{h,i}=\lambda_i[I_{x_i}h-\xi_h x_iG(x_i)+
\eta_h\mathbf1_{x_i=x_*}]\). Thus the only extra term
is at \(p\) if \(r\) is penultimate, at \(q\) if third-last,
and neither if \(r\) precedes both.
These are actual chronological masks, not screens on nominal
interpolation nodes.

A necessary scalar gate independent of the contact parameter
is the determinant of \(Q_p,Q_q\) on
\[
          X(X-1)(X-p)(X-s)\langle 1,X\rangle .
\]
Indeed \(H\subset B_5\) has dimension at least three and
its intersection with the two vanishing tests has a nonzero
element. This is only a necessary gate when that intersection
has dimension two; a vanishing determinant does not automatically
pay both original column restrictions.

For completeness in the regular rank-three case, if evaluation
on \(H\) at the last three true clocks is full and the first two
donor evaluations on \(V\) are independent, the two original
\(Q\) restrictions suffice for the specified scalar adjoint and
\(\delta|_V\) laws. The free chronological coefficients at
columns \(j\ge2\) solve the target \(C_{h,j}\) in the later
evaluation spans: the restrictions are exactly the two late
compatibilities, and the third-early column has three independent
later reads. Then solve each later row's first two donor taps
for the desired \(\delta|_V\). The agreement at the first
two adjoint columns follows from the actual Fubini identity on
\(V\) and their independent evaluation columns. This is
scalar-design sufficiency under the displayed ranks, not a
claim of a verified new ordinary-twelve tableau.

## Exact projective contact compression for a changing mesh

For a rank-three canonical head put
\(P_s(X)=X(X-1)(X-s)\) and \(q_j=Q_p(P_s X^j)\), \(j=0,1,2\).
Its actual projective contact on these same three powers has
coordinates
\[
 L_j=P_s(a)a^j-\omega P_s(b)b^j,\quad
 a=\frac{N}{D},\ b=\frac2\theta,\quad
 N=12\theta^2-45\theta+40,\ D=15(\theta-2)^2,\quad
 \omega=\frac{(\theta a)^3(3(\theta a)^2-15\theta a+20)}{16}.
\]
On the guarded head the two atomic sites are distinct.
At least one of their coefficients on \(P_s\) is nonzero
because both sites are nonendpoints and cannot both equal \(s\).
The actual condition that \(Q_p\) vanish on
\(H\cap\{h(s)=0\}\) is that the \(q_j\) lie on the
line spanned by \(L_j\).

Equivalently enforce the cubic recurrence
\[
          \theta Dq_2-(\theta N+2D)q_1+2Nq_0=0
\]
and the signed atom ratio
\[
 (q_1-aq_0)P_s(a)-\omega(q_1-bq_0)P_s(b)=0.
\]
The recurrence is the exact order-two sequence recurrence for
the two support sites. Within its two-dimensional solution space,
the second equation fixes the actual weight ratio, even when a
single atom disappears at \(s\), or \(q_0=0\).
The ratio numerator, after removing only the original guarded
\(N,\theta-2\) factors, is
\[
 120\theta(\theta-2)(q_1D-q_0N)(N-D)(N-sD)
 +N^2(3\theta^2N^2-15\theta ND+20D^2)
                   (q_1\theta-2q_0)(2-s\theta).
\]
It has the exact universal factor \(\theta N-2D\), the
excluded coincident-atom branch. Dividing gives a polynomial
of degree at most nine in \(\theta\). No denominator such
as \(q_0\), \(a-s\), or \(b-s\) is introduced. The replay
checks both compressed identities exactly in characteristic
zero. These are useful cheap necessary gates when varying
\(l,r\), not numerical equalities or a real case census.

## All 24 exact placements on the selected algebraic fibre

Fix the degree-24 real scalar fibre of the ingress, including
the actual first \(l=3/5\) and second \(t\). There remain exactly
four distinct unused physical interior labels, one of them \(r\).
There are \(4!=24\) chronologies for these four, six for each
placement of \(r\). The same exact fixed polynomial root boxes
allow outward evaluation of the genuine late determinant in
every one. The certified strict lower bounds on the magnitudes
are:

| Position of \(r\) in the six interior reverse receivers | Choice count | Absolute determinant \(>\) |
| --- | ---: | ---: |
| third | 6 | 34 |
| fourth | 6 | 468 |
| fifth | 6 | 4981 |
| sixth | 6 | 118 |

The computation retains the spike at each actual slot, and
checks the nonzero \(k\) and last-\(r\) pivot in the same real
embedding. Thus **no placement of \(r\)** on this one exact
scalar fibre can reach ordinary twelve with the stated genuine
old plane and \(H\). The arithmetic and proof are independent
of a particular forward contact and of the zero late taps of
the ordinary-eleven example. They do not exclude another
initial clock, another old truthful horizon, or a different
real scalar geometry. Any numerical movement of those
parameters is exploratory only.

## Replay

Run `SYMPY_GROUND_TYPES=flint python3 -B verify.py` and
`sha256sum -c MANIFEST.sha256`. The script first replays
the pinned previous literal ingress. Use `--ingress` and
`--old` if the two canonical dependency paths are not
relative siblings.
