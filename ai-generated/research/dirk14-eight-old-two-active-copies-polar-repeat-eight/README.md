# A separated polar fourth and genuinely independent fifth-occurrence repeat

This is a positive literal eight-reverse-row and signed scalar
fixture for the [two-active-old-copy frame](../dirk14-eight-old-two-active-copies-six-scalar/README.md)
with one repeated proper late clock. The fourth-occurrence
[Lobatto repeat](../dirk14-eight-old-two-active-copies-lobatto-repeat-seven/README.md)
cannot continue; here the duplicate occurs as the **fifth**
proper off position. It has a new independently live profile.
The four remaining physical late rows and final order
conditions are not asserted.

## Why the surviving regular pooled placement is polar

Use the notation and the denominator-free contact transfer in
the [distinct cap](../dirk14-eight-old-two-active-copies-distinct-cap/README.md).
A fourth distinct proper off contact is \(w\). The marked and
scalar differences on any independent fifth-occurrence repeat
at an earlier label \(u\) force
\(q_*(u)=JC_*(u)=B_{1*}(u)=b_{0*}(u)=0\). These follow by
subtracting the two real row equations with distinct heights,
since a correction supported at the duplicated label cancels in
the second mark minus \(u\) times the first. The contact identity
then gives \(F_*(u)^2=k_*q_*(u)=0\).
In a full frame the \(k_*=0\) branch is impossible by the
original signed monomial argument. The exact transfer
\(k_* B_{1*}-F_*L_*=k_* P/(\alpha(1+1/5))\) thus forces
\(P(u)=0\). The only proper root is \(w\).
At \(w\), \(F_*(w)=F(w)+\theta q(w)=F(w)-R(w)\).
Therefore the distinct fourth row must be polar:
\(F(w)=R(w)\ne0\). We now realize this very case by exact
algebra, without dividing by its zero scalar pivot.

Normalize \(w=1\). Put \(f=F'\), \(r=R'=1/5\) and
\(p=F(1)=R(1)\). For \(H=h_1t+h_2t^2+h_3t^3\)
with \(h_1\ne0\), compare coefficient \(t^n\) in
\(JC+Hq=CR\), using \(C=(JH+HF)/k\) and
\(kq=FR-frt(t-1)\). This gives
\[
 [fr+(r-f)/n]h_{n-1}+(1/n-r)(f+1/(n-1))h_{n-2}=0
 \quad(2\le n\le4).
\]
The nonzero \(h_1\) follows from the simple origin of \(C\)
and \(k\ne0\). Thus \(f=1/3\), \(h_2=-5h_1,\ h_3=5h_1\),
and \(k=35h_1/12\). The three earlier proper nodes are roots
of the cubic
\[
 \frac{C(t)}t=\frac{12}{35}\left[
   (p-1/3)(1-5t+5t^2)+5t/6-10t^2/3+35t^3/12
 \right].
\]
It has one simple root in each interval cut by the two
roots of \(1-5t+5t^2\): the cubic is strictly positive at the
smaller knot, negative at the larger, and its leading
coefficient is positive. Choose \(p=1/8\), giving
\(C=t(2t-1)(7t^2-7t+1)/14\), with all three proper labels
distinct from \(0,1\). At the fourth row its original scalar
hull gives \(J[(t-1)C](1)=K[(t-1)C](1)=0\).
The exact fourth height is \(s_w=H(1)-k C(1)/F(1)=-2h_1/3\).
At the immediately repeated label the new self is zero,
but the new height remains independent.

## Literal eight rows and attached scalar rule

In reverse order use
\[
 0,\quad 2,\quad 3,\quad 1/2,\quad 1/2-\sqrt{21}/14,\quad
 1/2+\sqrt{21}/14,\quad 1,\quad 1 .
\]
The two actual shared taps at an off row are
\((s/\eta)\lambda_a,(s/\eta)\lambda_b\), where
\[
 \lambda_a=649/720-77\sqrt{21}/2160
               +(-503/120+77\sqrt{21}/1080)t,\qquad
 \lambda_b=t .
\]
Take local \(h_a=4/3\), \(h_b=-h_a\lambda_a'\) and
\(\eta=h_a\lambda_a(0)\ne0\).
The first three off heights are \(\eta t(1-5t+5t^2)\);
the two actual heights at \(1\) are \(-2\eta/3,-4\eta/3\).
The repeat's last tap (self) is zero and its tap to its first
copy is nonzero. All other taps are chronological, not just
grouped scalar data. The replay verifies the actual six
scalar and two marked equations in \(\mathbb Q(\sqrt{21})\),
including the original polar row and its distinct successor
at the same scalar label. This is not a row merge.

Fix \(\rho=1/1000\) so physical \(X=\rho Y\).
There are twelve distinct scalar labels; let \(L\) hull the
three prescribed nonrepeated proper off labels at physical
scale. The full scalar hull is
\(\Omega=X B (X-\rho)L Q_4\), with \(Q_4\) monic degree four.
Use a constant diffuse cofactor \(U\). The assigned three
cardinal numerators equal \(X_i U/s_i\) and the two hull
moments satisfy \(I(\Omega)=I(X\Omega)=0\).
With \(W'=X(1-X)(X-2\rho)(X-3\rho)(X-\rho)\), these five
conditions are the linear tests on \(Q_4,U\) in the replay.
The first three are the tests against \(P_2\) for \(W' Q_4\),
using \(L/(X-X_i)\); the last two are against \(L,XL\).
The four filler roots have strict rational sign brackets
and all scalar cardinal numerators and derivatives are live.
No prescribed height is attached to the pooled repeat:
use its actual scalar numerator to compute the required
\(\overline s=\rho U/\kappa\), and solve the two-by-two
weight split with the two distinct physical heights.
The two split shares are both strictly nonzero.
This adds no fictitious stage and retains exactly twenty
physical weights, old and late. The seven \(BP_6\) moments
and live restore divisor are independently read.

## Replay

Requires SymPy and python-flint.
Run python3 -B geometry.py and python3 -B replay.py in that
order, and compare with expected.txt. Run
sha256sum -c SHA256SUMS to verify packet bytes.
