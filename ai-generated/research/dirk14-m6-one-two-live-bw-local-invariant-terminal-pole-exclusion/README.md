# Real DIRK14 M6 (1,2): no local cubic can end before literal raw 18

**Exact scope.** Original real ordinary order-14 lower triangular
RK, width 19, full \(E_{11}\), actual \(M_6\) double gain
\(E_7\to E_8\), core dimensions \((k,z)=(1,2)\), both numerical
\(q,bw\) pools live, and local actual \(0\ne d=D_3\in U_r\).
Then the last forward physical support index of \(d\) is
literal raw 18. The proof closes the shared terminal pole
exception of the [original last-support restriction](../dirk14-m6-one-two-live-bw-local-cubic-last-support/README.md).
It does **not** rule out \(d_{18}\ne0\), a pole at another
clock, another \(M_6\) rank cell, or width 19 in general.

## 1. Assume the actual simultaneous terminal pole

If the last \(d\)-live physical row \(j\) is before 18,
the last-support restriction proves all of the following
on the original tableau:
\[
 f_5=3,\qquad F_4=U_f,\qquad
 M_4=U_r+\mathbb R q L_r(c),\qquad
 F_5=U_f+\mathbb R\big(wL_f(c)+u_f\big).
\]
Here both \(L_r,L_f\) are genuinely affine with simple
root 1, \(u_f\in U_f\), and literal raw 18 has \(c_{18}=1\),
\(b_{18}q_{18}\ne0\), \(w_{18}\ne0\), with \(R(1)\ne0\)
for the original \(bw=qR+\ell\), \(\ell\in U_r\).
The local reverse line \(U_r=\mathbb R d\) is supported
at a single numeric \(\theta\ne1\), because the latest
\(d\)-live raw is the first nonzero weighted inverse
clock. The actual terminal (raw 19) remains a distinct
b-live unit row. We do not discard either of these
two physical terminal-unit carriers.

Write \(V=\operatorname{Ann}U_r\). The
[original Gram proof](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
gives \(bU_f\subset U_r\), \(bw=qR+\ell\), and the actual
local generators \(1,w,U_f\). Away from \(\theta\),
the local trace \(V\) is the full raw coordinate space
and \(bU_f=0,\ bw=qR\) hold there pointwise.
Use the
[all-count pooled profiles](../dirk14-m6-one-two-live-bw-all-head-count-profiles/README.md):
every true head has \(\mu_{qw}\ne0\), and on any head
\(t\), \(f(t)\ne0\), where \(f=G/\gcd(G,S)\).
With \(\gamma_t=-u(t)/f(t)\), possibly zero, those
profiles give
\[
 B_t(1,1)=\mu_b(t)=\beta_t+R(t)\gamma_t^2\mu_{qw}(t),
 \qquad B_t(1,w)=R(t)\gamma_t\mu_{qw}(t),\qquad
 B_t(w,w)=R(t)\mu_{qw}(t).
\]
Here \(u=S/\gcd(G,S)\), \(B_t\) is the actual localized
ordinary pairing, and \(\beta\) is the fixed positive
Lobatto measure on its support, zero elsewhere.
The equality for \(B_t(w,w)\) uses \(\ell(w_t)=0\)
in the original numerical space. The middle and
first equalities follow from \(\mu_q=\gamma_t\mu_{qw}\)
and the ordinary-difference numerator after exact
cancellation; no division by \(\gamma_t\) is used.

## 2. Every true forward core outside theta is a literal singleton

The [actual invariant fourth chronology](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md)
places the two forward core lines at the first two
distinct nonzero abscissa debuts in physical order,
one line at each, nonzero at its own debut.
Fix either such core clock \(t\ne\theta\).
Its actual raw trace dimension is its local core
dimension one, plus one if headed, plus one if
formal (its unit is independent of the core and head).

If \(t=1\), it is formal and headed, with two
different physical b-live raws 18 and 19.
Both have zero core entry by \(bU_f=0\) there.
The local dimension is three, so at most one
actual raw can carry the local core. This argument
keeps the terminal repeat and uses no \(q\)
division at either vanishing factor.

If \(t\ne1\), both \(L_r(t)\) and \(L_f(t)\) are
nonzero. A localized genuine \(g\in U_f=F_4\)
has the property that \(qL_r\,g\) annihilates
all three actual local generators \(1,U_f,w\):
use \(1,U_f,wL_f+u_f\) as local generators instead,
of grades at most five, and the true \(4+5\le9\)
pairings by \(qL_r\in M_4=\operatorname{Ann}E_9\).
These are actual global products with the localized
\(g\), not products of unattained subspaces.
Because the local \(V\) is full raw and \(L_r(t)\ne0\),
\(qg\) is zero on each raw there. Thus at this clock
both individually \(b\)-live and individually \(q\)-live
raws have zero core entry. Count the nonmask slots:

* A nonformal unheaded block is already all core.
  A nonformal headed block has one extra dimension,
  and its nonzero \(\mu_{qw}\) gives a \(q\)-live raw
  with nonzero \(w\), supplying one nonmask slot.
* A formal unheaded block has one extra dimension.
  If it is the optional headless \(q\)-live \(a\),
  the nonzero \(q\) pool supplies the nonmask slot,
  even when the actual ordinary pool cancels.
  Otherwise the all-count profile makes it a
  \(J\)-root or the terminal unit, and its actual
  ordinary pool is the nonzero \(\beta_t\), by
  the vanished ordinary difference there.
* A formal headed block has two extra dimensions
  and is a fixed Lobatto label. If \(R(t)\ne0\),
  the displayed \(1,w\) Gram determinant is
  \(\beta_t R(t)\mu_{qw}(t)\ne0\), so the ordinary
  form on the actual full raw space has at least
  two nonzero diagonal weights, including when
  \(\mu_q(t)\) happens to vanish. Both are nonmask.
  If \(R(t)=0\), the ordinary pool is \(\beta_t\ne0\),
  and actual \(bw=qR=0\) makes \(w=0\) on every
  \(b\)-live raw. Independently the nonzero
  \(\mu_{qw}\) gives a \(q\)-live raw with \(w\ne0\).
  These are two **different raw coordinates**,
  with zero core at both. No positivity of either
  leading individual raw is used.

In all cases the real line \(U_f|_t\) is supported
on at most one actual raw because the dimension
of the trace counts **physical** coordinates here.
It is nonzero at the true debut, so it is exactly
the line of that singleton indicator. This proves
the required assertion independently at every
forward core clock off \(\theta\), including cases
with extra physical raws at the same clock.

## 3. The actual fifth direction cannot pass the next two clocks

At least one of the two distinct core labels is
off \(\theta\), so choose its singleton as the
literal mask. Leave the entire other localized
line unchanged: its block may have repeated raw
entries, signed weights, or a nonclass trace.
At least nine distinct head labels have nonzero
numerical \(bw\) pool by the true polynomial
\(R\) and the twelve live \(q\) pools. Omit
numeric zero, \(\theta\), and the whole other
core block. The remaining labels each have an
actual ordinary-live raw, where \(U_f\) is
zero by \(bU_f\subset U_r\) off \(\theta\).
There are therefore at least two distinct
nonzero physical outside clocks, without
assuming that a repeated numeric copy of the
singleton label is itself in the mask.

Now the
[actual one-indicator, one-local-line obstruction](../dirk-one-indicator-one-local-mask-fifth-rank-obstruction/README.md)
applies to \(U=F_4,W=F_5\). Its \(C(2)\), the
true forward shifts, and the \(H_2,H_3,AH_2,H_4\)
memberships are the original flags. The two
core labels, in either physical debut order,
are exactly its required first two distinct
nonzero clocks. Even if the other line is not
a literal indicator, the same unmodified-prefix
proof gives the fifth-rank contradiction.
Consequently the simultaneous terminal pole
with \(j<18\) is impossible, as asserted.

The other local branches and detail at literal
\(d_{18}\ne0\) remain separate; neither the
invariant fifth rank three nor the actual
local cubic is globally excluded here.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The replay pins the original support, pooling,
and forward chronology; both exact modes also
re-run the indicator determinant packet of the
matching mode. No compiler is run.
