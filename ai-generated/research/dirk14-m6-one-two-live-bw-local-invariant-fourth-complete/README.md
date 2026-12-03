# Real DIRK14 M6 (1,2): the live-pool local cubic cannot have an invariant fourth at fifth rank three

**Complete exact scope.** Original real ordinary order-14
lower triangular RK, width 19, full \(E_{11}\), actual
\(M_6\) double gain \(E_7\to E_8\), actual \((k,z)=(1,2)\),
nonzero numerical \(q,bw\) pools, and actual local
\(0\ne d\in U_r\). There is no such original tableau
with \(f_5=3,\ F_4=U_f\). In particular no assumption
on the last physical support position of \(d\), on
individual ordinary signs, or on algebra closure
at the reverse clock is used. This is independent
of the terminal-pole exit and does not treat
\(f_5=4\), the escaping fourth, or width 19 in general.

## 1. Actual masks except at one common affine root

Let \(U_r=\mathbb R d\) be supported at \(\theta\).
The [local-cubic grade proof](../dirk14-m6-one-two-live-bw-local-cubic-last-support/README.md)
gives the actual bands
\[
  M_4=U_r+\mathbb R qL_r(c),\qquad
  M_5=U_r+q L_r(c)P_1(c),\qquad
  F_5=U_f+\mathbb R(wL_f(c)+u_f)
\]
for nonzero constant-or-affine \(L_r,L_f\) and \(u_f\in U_f\).
From the [original Gram proof](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
we have \(bU_f\subset U_r,\ bw=qR+\ell\),
\(\ell\in U_r\), \(\deg R\le3\), and at least twelve
nonzero numerical \(q\) pools. Pair the genuine fifth
vector by \(b\) into \(M_5\) and compare the numerical
pools on those labels. The degrees are less than twelve,
so, for an actual affine-or-constant \(A_1\),
\[
                         R L_f=L_r A_1 .                  \tag{1}
\]
In particular if \(R(t)=0\) and \(L_r(t)\ne0\),
then \(L_f(t)\ne0\). Otherwise the nonzero left side
has a double root at \(t\) and degree at most two,
which forces the affine right-hand factor \(L_r\)
to have its root there as well (a constant \(L_r\)
would give degree at most one).

Use the [all-count pooled profile](../dirk14-m6-one-two-live-bw-all-head-count-profiles/README.md)
and write \(J=\gcd(G,S)\), \(f=G/J\), \(u=S/J\).
On any head \(t\), \(f(t)\ne0\), \(\mu_{qw}(t)\ne0\),
and \(\gamma_t=-u(t)/f(t)\) is allowed to be zero.
The local ordinary form on \(1,w\) is
\[
 B_t(1,1)=\beta_t+R(t)\gamma_t^2\mu_{qw}(t),\quad
 B_t(1,w)=R(t)\gamma_t\mu_{qw}(t),\quad
 B_t(w,w)=R(t)\mu_{qw}(t),
\]
by the exact \(\mu_{bw}=R\mu_q\) profile, the
canceled ordinary difference and \(\ell(w_t)=0\).
The determinant is \(\beta_t R(t)\mu_{qw}(t)\).
Here \(\beta_t>0\) at any formal head because
formal labels are fixed Lobatto sites. These
identities impose no sign on individual raws.

Away from \(\theta\), the local trace of \(V=\operatorname{Ann}U_r\)
is full raw and \(bU_f=0\) pointwise there.
Also, at any clock with \(L_f(t)\ne0\), the
local generators \(1,U_f,w\) have actual
extensions of grade at most five:
replace \(w\) by the paid \(wL_f+u_f\) up to
a core vector and a scalar. Thus for a
genuine localized \(g\in U_f=F_4\),
the actual covector \(qL_r g\) kills that trace by
the \(4+5\le9\) pairing, and \(qg=0\) raw there
if the trace is full raw and \(L_r(t)\ne0\).
In a headless block, \(1,U_f\) already suffice
and no \(L_f(t)\) guard is needed.

By the [invariant fourth chronology](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md),
each forward core line is one-dimensional, active
at its true debut, and the two labels are the
first two distinct nonzero physical forward clocks.
At a core clock \(t\ne\theta\) the following count
of nonmask slots makes the line a literal singleton
unless one of the stated exceptions occurs:

* Unheaded nonformal: the local trace is entirely
  the core. Unheaded formal: reserve one outside
  slot with nonzero actual ordinary weight, if
  \(\mu_b(t)\ne0\). If this pool vanishes, the
  canceled ordinary difference shows it must be
  the optional headless \(q\)-live \(a\) (all other
  formal headless labels have \(\mu_b=\beta_t>0\)).
  If \(L_r(a)\ne0\), the nonzero \(q\) pool and
  the true headless grade-four product give a
  nonmask \(q\)-live raw. Thus the only headless
  exception has \(t=a,\ \mu_b(t)=0,\ L_r(t)=0\).
  At that \(a\), \(R(a)=0\) already follows from
  \(\mu_q(a)\ne0,\ \mu_{bw}(a)=0\).
* Headed with \(R(t)\ne0\): the ordinary form gives
  a nonmask \(b\)-live raw by \(B_t(w,w)\ne0\)
  if nonformal, or two by the rank-two determinant
  if formal. These fill all extra dimensions.
* Headed with \(R(t)=0,\ L_r(t)\ne0\): by (1)
  \(L_f(t)\ne0\). The paid \(qg=0\) gives a
  nonmask \(q\)-live headed raw from \(\mu_{qw}\ne0\).
  If formal, the additional required nonmask raw
  is \(b\)-live with \(w=0\), since the original
  \(\mu_b=\beta_t\ne0\) and \(bw=qR=0\) holds
  pointwise off \(\theta\). Thus the only headed
  exception has \(R(t)=L_r(t)=0\).

Both exceptions require the unique real root \(\rho\)
of a nonconstant affine \(L_r\), and \(R(\rho)=0\).
There can be at most one such clock off \(\theta\);
the count does not presume any of its masks are
already literal. Everywhere else off \(\theta\),
the number of extra raw slots was exhausted, so
the line lies on at most one actual raw coordinate,
namely its nonzero debut.

If at least one core clock is not among
\(\theta,\rho\), its literal singleton gives an
immediate [one-indicator/local-line exclusion](../dirk-one-indicator-one-local-mask-fifth-rank-obstruction/README.md).
Indeed at least nine different numerical \(bw\)
pools are live, and away from \(\theta\) all
ordinary-live rows are outside both core supports.
Omitting numeric zero, \(\theta\), and the other
entire core block still leaves two genuinely
outside nonzero clock labels. The true \(C(2)\)
and grades four and five are the original ones.
We may therefore assume both core clocks are
exactly \(\theta,\rho\), distinct and nonzero.

## 2. At theta a class trace gives an aggregate indicator

If \(L_f(\theta)\ne0\), the
[local fibre theorem](../dirk14-m6-one-two-live-bw-local-cubic-support-fibres/README.md)
shows \(d\) has two opposite physical entries,
so the actual local \(V_\theta\) is a class
algebra (one pair class, all remaining rows
singletons). This is a real coordinate-class
trace, not an order-preserving fold.
Also \(L_r(\theta)\ne0\) since its sole root
is the other core label. The true local
\(qL_r g\) annihilation above means any
class with nonzero \(q\) pool has zero \(g\),
by testing with its actual indicator in
\(V_\theta\). The same for ordinary-live
classes follows from \(bg\in U_r\).
The slot counts of Section 1 now apply to
**classes** rather than raw coordinates.
In particular the rank-two ordinary form
at a formal headed \(R\ne0\) block counts
two ordinary-live classes. At a formal
headed \(R=0\) block, class indicators
kill \(\ell\), so a class of nonzero ordinary
mass has \(w=0\), separate from a \(q\)-live
headed class. At headless \(a\), if it is
\(\theta\), the local \(q\) pool pays the
slot even with a canceled ordinary pool.
Hence the true \(U_f|_\theta\) line is a
literal indicator of one actual class
and is active at its own debut.

The [actual aggregate-indicator obstruction](../dirk-one-aggregate-indicator-one-local-line-fifth-rank-obstruction/README.md)
now excludes it, even if that class has two
physical raws. The other localized line at
\(\rho\) is not folded. The same outside clock
count (omit \(\theta,\rho,0\)) applies.
We conclude \(L_f(\theta)=0\). Now \(L_f,L_r\)
are affine with different roots, and (1) and
\(R(\rho)=0\) give \(R\) a nonzero scalar multiple
of \(L_r\). In particular \(R(\theta)\ne0\).

If \(V_\theta\) is still a class trace at this
pole, the same indicator conclusion follows
**without using \(q\) separation** there:
ordinary rank is enough for a headed block
because \(R(\theta)\ne0\); in the headless
formal case \(\theta\) cannot be \(a\), since
\(R(a)=0\), so its pool is \(\beta_\theta>0\).
The nonformal headless case is all core.
Thus the actual trace at \(\theta\) must
genuinely fail to be a class trace if the
hypothetical tableau exists.

## 3. A triple support cannot carry the remaining line

By the local fibre theorem \(d\) then has
exactly three physical carriers at \(\theta\);
at two it would be a difference and give
a class trace. The block is headed with
three distinct \(w\)-amplitudes there.
The \(\theta\)-core vector \(g\) is constant
on its three \(d\)-live raws, say \(g_i=k\)
for those indices, by the true grade-four
multiplication result. The local \(V\)-trace
has dimension two if nonformal and three
if formal (one core plus one head plus
possibly one independent unit). Since
\(V_\theta=\ker(d|_\theta)\), there are only
these three raws, or just one extra raw
in the formal case.

If the constant \(k\) is zero, the nonzero
core must be the singleton on the extra
raw, already impossible. If \(k\ne0\)
and there is no extra row, the line is
the actual indicator of all three.
If the extra row has core value \(0\) or
\(k\), the line is also an actual indicator,
of the three or of the full block. All
those indicators, necessarily including
the true debut, are excluded by the
aggregate-indicator lemma.

The only remaining possibility would be
a formal headed block with a fourth raw
of nonzero core value unequal to \(k\).
But \(bg\in U_r=\mathbb R d\) forces \(b=0\)
on that fourth raw and makes the three
ordinary weights on the \(d\)-support
proportional to \(d\). Thus the **entire**
local ordinary covector is proportional
to \(d\), so \(\mu_b(\theta)=\mu_{bw}(\theta)=0\)
by \(d(1)=d(w)=0\) there.
Since \(R(\theta)\mu_{qw}(\theta)\ne0\),
the exact formula \(\mu_{bw}=R\gamma_\theta\mu_{qw}\)
then forces \(\gamma_\theta=0\), and hence
\(\mu_b(\theta)=\beta_\theta>0\), a contradiction.
This exhausts the only possible nonclass
theta-block and completes the original
local invariant rank-three exclusion.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The receipt verifies the original flags, fibre,
and formal-pool sources, and re-runs the pinned
multi-row indicator arithmetic in its correct
mode. No additional numerical tableau premise
or native Lean proof is used.
