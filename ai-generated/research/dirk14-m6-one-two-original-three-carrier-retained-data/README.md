# Real DIRK14: exact retained data and literal raw 17 in the three-carrier (1,2) residual

**Exact result.** In an original real ordinary lower triangular
19-stage order-14 Runge–Kutta tableau, full \(E_{11}\),
actual \(M_6\) double gain \(E_7\to E_8\) and
\((k,z)=(1,2)\), assume the remaining actual
\(f_5=3\) escaping fourth with three local
cubic carriers. Two retained ordinary
coefficients on that support are nonzero,
and their signed sum is nonzero.
Literal raw 17 has a different nonzero
inverse clock, an actual nonzero
lower charge, and the exact last-column
entries below. Off the common affine pole,
the two three-carrier remnants have the same
actual high ratio (possibly zero), and
the missing core can be chosen supported
exactly on the three-carrier block.
These are necessary results, not a class
quotient or an exclusion of this width.

## 1. The actual three raw amplitudes and their two retained weights

Use the [original three-carrier necessity](../dirk14-m6-one-two-original-three-carrier-necessity/README.md)
and [local-cubic rank and pivot](../dirk14-m6-one-two-live-bw-local-cubic-last-support/README.md).
Write the support of \(d\) as the three
forward indices \(i_1<i_2<i_3=18\), all at
\(\theta\), with \(s=1-\theta\ne0\).
The actual \(d_3=b_3s^3/6\ne0\) and
\(b_3\ne0\), where subscripts \(1,2,3\)
here refer only to those three raw rows.
The [true fibre theorem](../dirk14-m6-one-two-live-bw-local-cubic-support-fibres/README.md)
gives \(F_4=\mathbb R v+\mathbb R X\),
\(X=w+u_X\), and distinct actual
amplitudes \(g_i\) of the missing
localized forward core at that clock.
Both \(v,X\) are constant on the three
raw carriers by the true grade \(4+6\).

Since \(b v,bg\in U_r=\mathbb R d\),
a nonzero constant value of \(v\) on
these three would make \(b_i\) a common
nonzero multiple of \(d_i\) there (use
\(b_3\ne0\)). The \(bg\) relation would
then force all \(g_i\) equal. Thus \(v=0\)
on the three raws. With \(X_i=W\) on
that support, write \(w_i=W-\gamma g_i\).
The actual \(bg\) relation is
\[
      b_i g_i=\lambda d_i,\qquad
                        \lambda=b_3g_3/d_3 .
\]
In particular \(g_1,g_2\ne0\): if either
were zero, its nonzero \(d_i\) forces
\(\lambda=0\), then \(b_3\ne0\) forces
\(g_3=0\), contrary to distinctness.
We do not assume \(g_3\ne0\).
When \(g_3=0\), \(b_1=b_2=0\)
as **original raw ordinary weights**.

Set \(d_i=\kappa/\prod_{j\ne i}(g_i-g_j)\),
where \(\kappa\ne0\) by the true fibre
theorem. In the [actual reverse compensation](../dirk14-m6-one-two-live-bw-local-cubic-ordinary-supported-reverse-charge/README.md)
raw 18 is removed as the first reverse
pivot. For \(i,j\in\{1,2\},i\ne j\), its
retained ordinary coefficients are exactly
\[
 \beta_i=b_i-\frac{b_3}{d_3}d_i
       =\frac{b_3d_i(g_3-g_i)}{d_3g_i}
       =-\frac{K}{g_i(g_i-g_j)},\qquad K=b_3\kappa/d_3\ne0 .
\]
Consequently both are nonzero and
\[
 \beta_1+\beta_2=\frac{K}{g_1g_2}\ne0,\qquad
 \beta_1 g_1+\beta_2 g_2=0,\qquad
 \beta_1 g_1^2+\beta_2 g_2^2=-K.
\]
The last two are identities in the
retained coordinates and are **not**
an identification of multiplication
with compensation for the missing
core. The first sum is the actual
ordinary mass on the three original
raws, not necessarily the entire
numerical pool at \(\theta\).

## 2. The actual first retained row is a distinct nonzero weighted clock

Literal raw 17 cannot be one of the
other two \(d\)-carriers. Otherwise it
is the first retained nonzero weighted
row in reverse, with normalized
\(x=1\) by the pivot scale \(s\)
and nonzero \(\beta\) by §1.
At a first weighted nonzero row with
normalized value \(a\), the actual
two [compensated scalar mates](../dirk14-m6-one-two-live-bw-local-cubic-ordinary-supported-reverse-charge/README.md)
give \((a-1)\mathcal R=\beta a^3/6\).
It is impossible at \(a=1\). Thus
\(d_{17}=0\) and \(\beta_{17}=b_{17}\).

If \(b_{17}=0\), the actual \(D_2\)
column of raw 17 gives
\(b_{18}s A_{18,17}=0\) (the literal
terminal has inverse value zero).
Then \(D_1\) gives \(A_{19,17}=0\)
as well. Thus its only possible nonzero
column entry is diagonal, and its
output weight is zero. The principal
minor dropping that stage preserves all
rooted elementary weights by the
causal coordinate projection, since
every retained input and output ignores
that column. This contradicts the
[unconditional ordered-field 19-stage floor](../../lean/DIRK-ORDER-FOURTEEN.md).
Thus \(b_{17}\ne0\).

If raw 17 were numerical forward one,
it is a different raw than the literal
terminal, with a full coordinate
trace at that clock (\(\theta\ne1\)).
All its \(U_f\) values vanish by
\(bU_f\subset U_r\) and \(b_{17}\ne0\).
Its actual \(w\) cannot be zero because
then its entire local profile \(1,U_f,w\)
would equal the literal terminal's.
Thus \(X=w\ne0\) there, and the genuine
compensated \(\mathcal R\) is nonzero
at the first retained reverse row
after the terminal. Both normalized
clocks would be zero, but the actual
\(T(\beta x)=\beta x^2/2-\mathcal R\)
there makes \(\mathcal R=0\), contradiction.
Likewise if \(c_{17}=\theta\) off the
support, the nonzero \(\beta_{17}\)
at normalized \(a=1\) contradicts
the first-mate test above. Thus
\(u=1-c_{17}\) satisfies \(u\ne0,s\).

Since \(d_{17}=0\), the actual
\(D_1,D_2,D_3\) terminal columns
give the explicit formulas
\[
 \begin{split}
  A_{17,17}&=\frac{u(2u-3s)}{6(u-s)},\\
  A_{18,17}&=\frac{b_{17}}{b_{18}}\frac{u^3}{6s(u-s)},\\
  A_{19,17}&=\frac{b_{17}}{b_{19}}\frac{u(3s-u)}{6s}.
 \end{split}
\]
Indeed subtract \(s\) times the
\(D_2\) column from the \(D_3\)
column, then substitute into \(D_2\)
and \(D_1\). In particular the strict
tap to literal raw 18 is nonzero.
No chronological assumption on the
numerical position of \(u\) between
\(0,s,1\) is made.

## 3. The off-pole retained ratios and the actual localized missing core

The escaping charge source gives
\(\mathcal R=\pi N d\) up to scale
and pointwise \(\mathcal R_i\) a common
nonzero multiple of \(\beta_i X_i\)
on the retained coordinates. Here
\(\pi\) denotes the causal projection,
not a numerical clock. Thus at the
two retained support raws it is
proportional to \(W\beta_i\).
Since the global multiplier is
\(R\propto L_r\), if \(R(\theta)\ne0\)
then both high ratios \(\eta_i/\beta_i\)
are the same real number (zero if
\(W=0\)). This is equality of measured
ratios at two actual rows, not equality
of their taps or ordinary weights.

In the same off-pole case let \(g_I\)
be the vector with the literal \(g_i\)
on the three carriers and zero
elsewhere. It is in \(V=\operatorname{Ann}d\)
and \(b(g_I)=0\), since \(d(g)=0\)
and \(bg=\lambda d\). Using the
actual \(bw=Rq+\ell,\ \ell\in U_r\),
the restriction \(w_i=W-\gamma g_i\)
gives
\[
 R(\theta)q(g_I)=b(wg_I)
     =W\lambda\sum_{i\in I}d_i-\gamma\lambda\sum_{i\in I}d_i g_i=0 .
\]
Hence \(g_I\in\operatorname{Ann}(U_r+qP_4)
=E_6+\mathbb R e_s\) by its actual
one-clock support. Its ordinary
pairings against \(P_6(c)+\mathbb R e_s\)
vanish (one clock and \(\theta\ne1\)).
The actual positive scalar split
and its \(F_6\) orthogonality, from
the [shared Gram/flag theorem](../dirk14-m6-one-two-live-q-gram-single-exception/README.md),
give \(g_I\in F_6\). Its localized line
is invariant under \(C\), so belongs
to the true \(U_f\). It is independent
of the old line \(v\), which is zero
on the three raws. Thus we may choose
this actual localized missing direction.
Equivalently the head gauge
\(w+\gamma g_I\) is constant \(W\)
on the support without changing
any measured ordinary or high
local linear profile.

If \(R(\theta)=0\), then \(W=0\)
because the lower line vanishes and
both \(\beta_i\ne0\); in that case we
do **not** infer \(q(g_I)=0\),
\(g_I\in U_f\), or equality of the
two high ratios. Even off the pole the
two retained rows cannot be identified
in the inverse triangle merely because
their ratios coincide: \(g_I\) is a
genuine different higher direction.
The present proof imposes no such
chronological quotient.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Exact rational products and independent dense moment/column
solves verify the two retained weights and literal raw17
formulas, including a zero original third amplitude.
The higher class/localization and deletion arguments
are mathematical. No Lean or stage bound is claimed.
