# Eight actual diffuse-D2 rows from a reciprocal-cubic head

This is an **exact rational eight-row reverse prefix**, distinct from
the [polynomial double-pole seven](../dirk14-diffuse-d2-double-pole-seven/README.md).
All eight physical weights in the local replay are individually live,
there is no repeated clock, and the sampled normalized cofactor is
genuinely nonpolynomial. Its true grade-ten space here has rank two
and its four true grade-nine numerator directions are independent.
The local weights are not a scalar integration rule. No signed
scalar attachment or ordinary order-fourteen tableau is claimed.

## The actual seventh-to-eighth equations

Use \(X=\eta Y\), \(\eta\ne0\), and write \(a_{ij}=\mathcal
M_{ij}b_j/(\eta b_i)\) for the literal normalized reverse triangle.
For a polynomial input \(p\), write \(Jp(Y)=\int_0^Y p(t)\,dt\).
Assume all original scalar reads through \(Y^6\) have the form
\[
 a(Y^j)_i=\frac{Y_i^{j+1}}{j+1}+c_i P_j(Y_i),\quad
 P_0=P_1=0,\quad \deg P_j\le j-1\quad(2\le j\le6).
\]
The already realized seven physical donors are the origin and
six distinct nonzero proper clocks, with hull
\[
 \Phi=Y^6+aY^5+bY^4+cY^3+dY^2+eY+f .
\]
At those proper clocks let \(c_i=Y_i/M(Y_i)\), with the
monic reciprocal denominator \(M=Y^3+uY^2+vY+w\) and
\(M(Y_i)\ne0\). The origin cofactor is zero; it is never
divided out. On the true weight side we require the original
incoming images of all four numerator directions \(q\in P_3\),
of inputs \(b_i c_i q(Y_i)\), to have degree-at-most-four
numerators after the \(\mathcal M/\eta\) action.

For \(q\in P_2\), let \(E_q\in P_2\) solve
\(q\equiv\Phi E_q\bmod M\), and make the exact polynomial divisions
\[
 m_q=\frac{q-\Phi E_q}{M},\qquad
 \mathcal I(m)=\frac{J(Ym)}{Y},\qquad
 M\mathcal I(m_q)=\Phi C_q+V_q,\quad \deg V_q\le5 .
\]
The correspondence \(q\leftrightarrow E_q\) is invertible because
\(M\) is monic cubic and is coprime to \(\Phi\).
Together with \(q=M\), these give all four input directions;
for \(q=M\) take \(m=1,E=C=0,V=YM/2\).
The exact scalar representative on all seven donors is \(Ym_q\).
There the image numerator is the polynomial
\(V_q+S_q\), where \(S_q=\sum_j [Y^j](Ym_q)P_j\),
of degree at most five before the top coefficient check.

For \(E=1,Y\), \(m_q\) has degree three and four respectively;
hence the requirement that \(V_q+S_q\) have degree at most four
forces precisely the following two leading equations on \(M\):
\[
 v=\frac{-3a^2-2au+8b+5u^2}{8},\qquad
 w=\frac{5a^3-5a^2u-16ab-5au^2+16bu+16c+5u^3}{16}.
\]
For \(E=Y^2\), the remaining leading equality is
\([Y^5]P_6=[Y^5]V_q\), since \([Y^5]m_q=-1\).
These assertions follow by ordinary polynomial division,
replayed symbolically.

At a separated live next receiver \(y\ne0\), write \(c_*\ne0\)
for its actual prospective cofactor, \(\gamma\) for the
literal normalized self, and \(\varepsilon=c_*M(y)-y\).
The incoming image polynomial is already fixed by the six
proper donor values. Only one physical input value, its own
self, differs from the scalar representative after the
receiver is added. Relative to the original paid scalar reads,
the entire scalar correction \(S_q\) cancels; the exact condition is
\[
 \varepsilon(\gamma m_q-\mathcal I(m_q))(y)
          +c_*\Phi(y)(\gamma E_q+C_q)(y)=0 .
\]
This is undivided even at \(M(y)=0\). At \(q=M\) it gives
\(\varepsilon(\gamma-y/2)=0\).

Here is the nonpolar \(\varepsilon\ne0\) branch. Put
\(\gamma=y/2\), and on \(E=1,Y,Y^2\) set
\(A_q=\gamma m_q-\mathcal I(m_q)\) and
\(\Gamma_q=\gamma E_q+C_q\), taken at \(y\).
The first exact cross minor of these two triples is
\(-y^2(u-a)^4/1536\); hence \(u=a\), \(v=b\), \(w=c\).
The minor for \(E=1,Y^2\) then becomes \(dy^3/20\).
It follows that \(d=0\) and \(\Phi=Y^3 M+eY+f\).
All three original equations on this branch are now
satisfied exactly by
\[
             \gamma=y/2,\qquad c_*=-y^4/(ey+f)
\]
whenever \(ey+f\ne0\) and the receiver is separated.
Indeed \(A_0=-3y^4/10\), \(\Gamma_0=3y/10\) and the
three equations require \(\varepsilon/(c_*\Phi(y))=1/y^3\).
The resulting \(\varepsilon=-y\Phi(y)/(ey+f)\) is live.
Also \([Y^5]V_q=0\) after this specialization, so no
unpaid quintic \(P_6\) coefficient is needed. The separate
\(\varepsilon=0\) equations allow only
\(y=(u-a)/4,\gamma=0\), provided still \(y\ne0,\Phi(y)\ne0\).
Neither branch by itself supplies the actual lower scalar
and grade-ten rows.

## Literal eight in the rank-two grade-ten branch

The selected chronological clocks are
\[
          0,\quad1,\quad1/2,\quad-1/3,\quad-3,\quad-2,\quad-5/41,\quad5/4.
\]
The hull of the first six proper clocks is
\(\Phi=Y^3M+q_0\), with
\[
 M=Y^3+\frac{973}{246}Y^2+\frac{26}{41}Y-\frac{838}{123},
 \qquad q_0=\frac{271}{246}Y+\frac5{41}.
\]
The actual cofactor on **all eight** is \(c_i=-Y_i^4/q_0(Y_i)\),
agreeing with \(Y_i/M(Y_i)\) at the six initial proper sites.
All denominators are live where used (the origin is
evaluated directly), and the eighth is genuinely in the
\(\varepsilon\ne0\) branch. Thus no tied or colliding head
is relabeled as a new physical row.

Use \(G_n=P_2=-q_0/6\), so the actual normalized \(G\)
input is \(Y^4/6\) on each row. Use \(P_3=q_0 L_3\)
with affine \(L_3\) fixed by the first two proper scalar
third reads. Choosing the fourth clock \(-1/3\) makes
the actual scalar fourth numerator divisible by \(q_0\)
as well. In general if the third clock is \(r\), the
residual of a proposed \(u_4\) at the fourth is
\[
  -\frac{u_4^3(r-u_4)(u_4-1)(r u_4+r+u_4)}{6r}.
\]
The noncoincident root \(u_4=-r/(r+1)\) gives this
choice at \(r=1/2\). Fit \(P_4,P_5,P_6\) through the
first three, four, five actual proper outputs respectively.
The seven chronological scalar row systems through these
degrees are literal Vandermonde systems. For the eighth,
fix the true self \(y/2\) and solve its original \(P_6\)
scalar equations on the seven earlier donor coordinates.
The replay separately checks all resulting original scalar
and marked comparisons, not merely these coefficient identities.

The actual \(H=\mathcal M G/\eta-G/2\) has a degree-two
numerator proportional to \(q_0\), as does \(D_3\), with
affine multipliers. Therefore the four true grade-ten
inputs \(G,YG,H,D_3\) lie on the two-dimensional
\(\langle G_n,YG_n\rangle\) numerator space, and all four
images have degree at most three. The true next direction
\(\mathcal M(YG)/\eta\) has numerator nonzero at the
root \(-30/271\) of \(q_0\); this gives a fourth
independent grade-nine direction together with the three
clock pads \(G_n,YG_n,Y^2G_n\). All four grade-nine
input images are degree at most four. The eighth also
has a live extra input pivot beyond \(P_6\), checked
directly by its difference from the prior scalar interpolant.

The replay binds a sample real scale \(\eta=3/7\) and
eight individually nonzero signed local test weights to
the literal raw triangle and checks all 56 scalar
comparisons and all eight incoming vector families.
These are graded original component tests, not an
assertion of a correctly weighted scalar rule or full
rooted order. In particular no later raw row, old
restoration, or narrower ordinary width is claimed.

Requires Python 3, SymPy and python-flint.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B identities.py | diff -u exact_expected.txt -
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
