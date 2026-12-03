# The shifted nonliteral prefix has ordinary polynomial fits of rank one or two

Assume an original strictly explicit 25-stage Runge–Kutta
tableau of order sixteen over a field with \(16!\ne0\),
with \(f_8=9\) in rooted grade (size minus one). Its
nonzero first seed \(s\) is supported on one nonzero
reflected clock and has invariant rank one in the
[exact weight-shift reduction](../erk16-width25-eighth-nine-nonzero-clock-first-seed-shift/README.md).
Assume its original terminal is nonliteral.
Use the genuine width-24 strict prefix and the
shifted output of that reduction. In this note
\(A,b,d,N,y,Y,F_j,E_j\) denote the **prefix** matrix,
shifted weights, true shifted quadratic seed,
transpose, reflected clock, mark and true
prefix spaces.

The resulting actual fifth fit has rank one or two,
with pairs
\[
                dw=dQ_w(y),\qquad bw=dB_w(y),\qquad
                            \deg(Q_w,B_w)\le(5,3).
\]
At rank two the base pair has degrees at most
\((4,2)\) and its first mark is another actual fit.
At rank one \(n=\#\{y_i:d_i\ne0\}\ge8\), and
\((f_5,f_6,f_7,f_8)=(5,7,8,9)\). These are
structural necessary conditions, not a statement
of order sixteen on the prefix.

## 1. True b-weighted fits and actual stopped primitives

The shift reduction gives \(E_8^\perp=D_6=dK[Y]_{\le5}(y)\),
\(n\ge7\), \(d\in E_{13}^\perp\), and the proportional
first seed on the prefix. The shifted positive-degree
monomial rows and corresponding quadratic-generated
flags \(Q_j\) are genuine rows of the prefix. They
annihilate \(E_{14-j}\) whenever required below:
before deletion, each shifted positive primitive
is its original paid primitive plus a linear
combination of the original \(s,Ns\), which
annihilate original \(E_{14},E_{13}\). Applying
true transpose and marks advances the budget
by one. Every such positive-degree shifted row
vanishes at the original deleted terminal.
This proves the annihilation on the prefix
without claiming order sixteen there.

For \(w\in F_5\) the actual products
\(dw,bw,Ybw,Y^2bw\) are in the full \(D_6\).
For the \(d\)-product this is the grade-\(13\)
pairing. For the ordinary products use the
original order on both true lifted vectors
\(w\in F_5,\ v\in E_8\): after shifting
\(b\), their additional pairing is a scalar
multiple of \(s^\top(w\odot v)\), zero at
grade thirteen, since the original \(s\)
has one clock. The two actual polynomial
comparisons through degree six on \(n\ge7\)
give the asserted \((5,3)\) bound.
Likewise \(bw\in D_6\) for every prefix
\(w\in F_7\): its possible shift term is zero
because the original \(E_7\) trace is uniform
on the physical original \(s\)-support and
\(s\) annihilates original \(E_8\).
Thus \(F_7\) vanishes at every physically
live offseed site for the shifted output.

Let \(S=\{i:d_i\ne0\}\), \(J_0=\{i\notin S:b_i\ne0\}\)
and let \(\mathcal H\) be the literal coordinate
space off \(S\cup J_0\cup\{o\}\), where \(o\)
is the true retained origin. It is \(Y\)-invariant.
Each such literal axis belongs to \(E_8\) by the
full band. It has zero anchor and all zero
scalar moments, so its scalar model vanishes
and \(\mathcal H\subset F_8\). To see that those
probes on a prefix \(E_8\) column are paid,
lift to original \(E_8\). The shifted scalar
row differs on that column by
\(\lambda sP(y)=\lambda P(a)s\), which annihilates
it; the deleted coordinate carries zero
shifted weight. Original separation and
the original scalar model therefore transfer.

For any actual seed pair \(b Q(y)=d B(y)\) on \(S\),
put \(V_0=b Q(y)-dB(y)\) and \(V=YV_0\). These
are the true unweighted and \(Y\)-weighted contrasts,
both supported offseed. If \(\deg(RQ)\le6\) and
\(\deg(RB)\le4\), the true unweighted port is
\[
                   (N(RV_0))_i=b_i I_{0,y_i}(RQ)
                   \qquad (i\notin S).
\]
Indeed the shifted constant primitive discrepancy
is the proportional first seed in \(D_6\), the
positive ones through degree six are in \(Q_6=D_6\),
and \(N(dRB)\) is in the same \(Q_6\).
The same assertion for \(V\) replaces \(R\) on
both sides by \(YR\). Independently, the unchanged
scalar moments of the shifted \(b\), and the true
signed \(d\) moments through thirteen, give
\[
 \sum_i R(y_i)(V_0)_i=I_{0,1}(RQ),
               \qquad \deg(RQ)\le15,\quad \deg(RB)\le13.
\]
These are paid even when the prefix lacks unary
order-sixteen equations.

## 2. Positive rank and the actual affine-fit dispatch

If the fifth fit were zero, \(F_5\subseteq\mathcal H\)
by its true zero seed, live offseed and origin
reads. The paid clock gain gives at least six
ranks in \(F_5+YF_5\subset F_6\cap\mathcal H\).
If this gives just six, that subspace cannot
be invariant, because the outgoing cost of
three would exceed \(f_7\le8\); another literal
mark supplies the seventh. Thus
\(\dim(F_7\cap\mathcal H)\ge7\).
The paid forward gains are usable here on the
true prefix: its pure ranks and scalar separation
are the original ones (deleting a nonliteral
terminal is injective on \(E_8\)).
Moreover primitive membership and original
strictness restrict to the prefix exactly.
Projecting off \(\mathcal H\) gives
\(\dim\Pi(F_8+A\mathcal H)\le9-7=2\),
since \(\mathcal H\subset F_8\) and
\(A(F_7\cap\mathcal H)\subset F_8\).
The [four-receiver argument](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
contradicts this by the first four retained
nonanchor labels and their genuine confluent
degree-eight primitives. Thus the fit is positive.

A nonzero seed pair of degrees \((3,1)\)
for \(Q,B\) is impossible: use \(V=YV_0\)
so that its second polynomial \(YB\) has
degree at most two. Its two true latest
distinct contrast reads and the moment
laws give the [paid cubic veto](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md#1-why-the-stopped-ports-survive-the-missing-terminal-axis).
The degree refund from \(Y^2 F_3\subset F_5\)
therefore puts \(F_3\subseteq\mathcal H\), so
\(h=\dim\mathcal H\ge2\).

For \(n\ge9\) the cross product between
any two fits has degree at most eight and
is zero at the \(n\) seed labels, hence it
is an identity. If \(n=8\), all signed
\(d\)-pools on the seeds are zero by the
true degree-thirteen moments; at least
\(m=16\) physical seeds are required.
There are at least eight ordinary nonzero
\(b\)-pools by the unweighted Cauchy
test. At most \(24-m-h\) have an offseed
live contributor. Thus at least \(m+h-16\ge2\)
nonzero seed-only pools make both \(Q\) and
\(B\) zero there, for every fit, by the
seed relation. These are double roots of
the cross product, again proving the
identity in degree eight.
In these ranges, all fits are polynomial
multiples of a fixed coprime pair. Rank
at least three would kill the top two
coefficients and supply the forbidden
\((3,1)\) pair. At rank two divide two
basis multipliers by their common gcd.
The divided pair still satisfies the
pointwise seed relation by coprimality.
If their maximum remaining degree were
at least two, the cubic veto would again
apply. Thus the multipliers span the
affine polynomials, giving a true pair
and its first mark, with base degrees
at most \((4,2)\).

For exactly seven seed labels the rank-seven
full weighted hull \(D_7\subset Q_7\) is
clock-invariant. The paid reverse outgoing
Hermite inequality from \(D_7\) to \(Q_8\)
gives at least eleven ranks: the true
transpose advances there, and every
required primitive is paid there, including
its constant discrepancy proportional to
\(d\). The reflected failed-block detector
uses the true scalar moments, which are
unchanged. The cap from \(Q_8\subseteq
E_6^\perp\) at width 24 is \(17-f_6\).
Hence \(f_6=6,f_5=5\).
The true \(F_6=F_5+YF_5\) increases the
positive seed polynomial trace by one,
keeping its kernel invariant. The outgoing
gain from this kernel forces \(r\ge2\).
As usual the unique new top degree makes
the fit basis consecutive, and the same
cubic veto shows \(r=2\) and earns the
same actual affine pair and mark.

In every case a one-rank fifth step would
force \(r\ge2\) by this invariant kernel
argument. Thus rank one requires the
double fifth-to-sixth step and
\((f_5,f_6,f_7,f_8)=(5,7,8,9)\).
In that case \(F_8=F_7+YF_7\) and hence
\(F_8|_{J_0}=0\). The rank-one conclusion
does not exclude any of its physical
origin alternatives.

## 3. Exact seven-label supplementary geometry

At \(n=7\) each separate signed physical
seed row kills \(E_7\) by its actual
degree-six multiplier. The rank of their
joint read \(\Theta\) on \(E_8\) is one
because their span meets \(E_8^\perp\)
in \(D_6\). Their signed pools are zero,
so \(F_8\cap\ker\Theta\) has rank eight.
The true \(W=F_7+YF_7\) lies in this
kernel and gains at least one rank by
the paid outgoing inequality. Hence
\(f_7=7\) and \(W=F_8\cap\ker\Theta\).
For every offseed axis its scalar/pure
decomposition in \(E_8\) has pure part
in \(W\). Its scalar model therefore
agrees with the axis at all physical
\(J_0\)-sites and at the origin.
Consequently \(J_0\)-labels are physically
distinct, and no such site other than
the true origin has reflected label one.
No numerical chronology is used.

At rank two the actual pure \(W\)-trace on
the seeds consists of the evaluations of
\(Q\) times polynomials of degree at most
four, where \(Q\) is the base fit. Its seed
kernel lies in the literal \(\mathcal H\).
These exact geometry and port statements
do not introduce a separate physical
terminal slot on the width-24 prefix.
