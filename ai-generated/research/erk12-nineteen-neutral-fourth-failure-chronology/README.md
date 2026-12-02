# The fourth physical failure exhausts the small neutral head rooms

**Result.** Suppose a real strict width-nineteen ordinary
rooted order-twelve ERK tableau has the actual flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),\quad
 BF_6\subset K
\]
and dual head length \(q=2\) or \(3\).
Here \(K\) is the largest clock-invariant part of
\(W=\operatorname{Ann}(E_6)\) and \(B=\operatorname{diag}(b)\).
Let \(r\) be the forward head length and \(N=r+q\).
There is an exact notion of positive fixed failure on
physical prefixes, defined below. Before the fourth
such failure, at least \(r+2\) effective head features
must already be visible. If \(\dim E_8=16\), at least
\(r+3\) must already be visible. Consequently
**\(q=2,\ \dim E_8=16\) is excluded** under the displayed
neutral premise, for every \(r\) and either actual
status of \(d=Ac-c^2/2\). At \(q=3,\ \dim E_8=16\)
all \(N\) head features must be visible by that cut.
Under either allowed \(q\), physical 18 is a local
redundant read, not a new feature or a fixed failure.

Use true grade equal to rooted size minus one,
\(c=A\mathbf1,\ C=\operatorname{diag}(c),\ Y=I-C\),
\(P_i=\mathbb R[X]_{\le i}\), and \(J\) for integration
from numerical zero. The notation follows the
[exact neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md).
Thus \(U,K\) are the maximal invariant subspaces of
\(F_6,W\), \(F_6=U+wP_{r-1}(C)\), \(W=K+sP_{q-1}(C)\),
\(\dim U=7-r,\ \dim K=5-q\), and
\[
  F(c)=e_{19}+U_0+wQ(c),\quad U_0\in U,\quad
  F=XD,\quad D=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
The actual positive fixed masses are at
\(\mathcal N=\{0,1\}\cup\Xi,\ \Xi=Z(D)\subset(0,1)\).
Write \(f=JF\). The genuine seventh pure room from the
[terminal ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
is \(F_7=U+wP_r(C)+\mathbb R f(c)\), with \(f(1)\ne0\)
at the literal honest unit.

## 1. The original prefix rank and its fixed failures

Use actual projections \(w^a\) onto single numerical
clock fibres, extended by zero. Let
\[
 \mathcal G=U+\operatorname{span}\{w^a:a\text{ effective}\},
 \qquad
 \mathcal H=\mathcal G+
             \operatorname{span}\{\mathbf1^a:a\in\mathcal N\}.
\]
Inactive \(w^a\)'s already lie in \(U\). Both spaces are
invariant under \(C\) on physical coordinates. The
local feature proof of the census gives
\(\mathcal H=K^\perp\): it is the direct sum of the
actual local \(E_6\) trace spaces, not a reduction of
\(A\) or a shorter tableau. \(\mathcal G\) is terminal-zero
and its localized ordinary pools are zero.

For any original clock \(a\), inspect extensions of the
literal prefix of stages on that very fibre. Its **first
failure** is the first physical row where the constant
one cannot be matched on the entire measured fibre
prefix by a vector in \(\mathcal G^a\). A fibre can
partially match one or several earlier same-clock peers;
no failure is asserted until a real prefix fails.
On a nonfixed clock the marker gives the constant in
\(\mathcal G^a\), so there is no failure. On each fixed
clock the nonzero ordinary pool and zero \(\mathcal G^a\)
pools force eventual failure. The numerical zero fibre
fails at actual physical 1, because every \(\mathcal G\)
value is zero there, whether or not stage 1 is scored.
On the unit fibre the marker agrees with one before
19, including any earlier unit peer; at the literal
terminal all \(\mathcal G\) values are zero. Thus unit
first fails at 19. All five positive interior failures
are before it. Let \(j_1<\cdots<j_5<19\) be their
physical indices and \(a_k=c_{j_k}\); these are
physical, not numerical, orderings of the five distinct
positive fixed interior values.

Call a head feature **visible before \(j\)** when, on
its own actual fibre prefix strictly before \(j\),
the restriction of \(w^a\) is not in the restricted \(U^a\).
This is a rank condition, not an inference from counting
occupied clocks or nonzero \(w_i\)'s. Let \(n_j\) be the
number of such visible head features. After quotienting
the prefix by the restricted \(U\), the visible fibres
have independent one-dimensional head directions.
Hence for any \(m\ge0\) the codimension of the restricted
\(U+wP_m(C)\) in the restricted \(\mathcal G\) is
\(\max(0,n_j-m-1)\), by evaluation on those distinct
numerical labels. An invisible fibre can be matched by
the original localized \(U\) room in this quotient;
no stage is dropped.

For any physical prefix the rank of \(\mathcal H\)
on it equals the rank of \(\mathcal G\) there plus the
number of fixed failures already seen. Indeed the
constant column for each fixed fibre becomes independent
of \(\mathcal G\) exactly at its first failure and
remains so. Appending one physical row increases
the rank of \(\mathcal H\) by at most one.
Therefore at a failure row there is no simultaneous
new \(\mathcal G\) rank, and in particular no new
effective head feature.

The true second adjoint \(h=2bYA-bY^2\) and its first
three clock marks are in \(W\), since their genuine
grades are at most five. For \(q\le3\) this puts \(h\in K\):
any nonzero degree-at-most-\(q-1\) quotient multiplier
would overflow to degree \(q\) within those marks
on at least \(q+2\) effective dual labels.
At physical 18 one has \(h_{18}=-b_{18}Y_{18}^2\ne0\)
by protection, strictness and the terminal unit, while
\(h_{19}=0\). The localized \(K\)-piece at \(c_{18}\)
thus expresses the \(\mathcal H\) read of actual 18
as a linear combination of earlier same-clock reads.
Physical 19 has a different clock by protection.
This proves the stated redundancy of 18, without
asserting a literal duplicate or an order-preserving
deletion.

## 2. The four-failure test using only genuine lagged corrections

For \(1\le k\le4\) let
\(H_k(X)=X\prod_{i<k}(X-a_i)\). For any scalar
polynomial \(P=H_k H\), the numerical \(P(c)\) can
be matched by \(\mathcal G\) on all strict predecessors
of \(j_k\): at each earlier failed clock \(P=0\),
and elsewhere use the separately available constant
matches multiplied by \(P(a)\) on their own fibres.
Zero is cleared by the initial \(X\).

For a genuine \(F_g\) correction space, impose
that the restriction of \(P(c)\) to that prefix can
be matched by \(F_g\). In the cases below this means
using its specified subspace in \(\mathcal G\) rather
than assuming all of \(\mathcal G\) is already grade \(g\).
The codimension imposed on \(H\) is at most the
codimension of that correction image in the restricted
\(\mathcal G\). Choose corrections \(u_H\) linearly on
the resulting subspace (choose a linear section of its
actual restriction map).
When \(\deg P\le g\), the genuine discrepancy
\[
                       A(P(c)-u_H)-(JP)(c)
\]
belongs to \(F_{g+1}\). It advances a true pair of
grade at most \(g\), with model \(P\). If its class
modulo \(\mathcal G\) is zero, strictness makes its
restriction to each failing fibre through its failure
equal to the constant \(-JP(a_i)\). Such a constant
cannot be matched there by \(\mathcal G\) unless it
is zero, by the actual definition of \(j_i\).
In particular \(JP(a_i)=0\) for \(1\le i\le k\).
Together with the roots inherited from its derivative
\(P\), this requires
\[
                     X^2\prod_{i<k}(X-a_i)^2(X-a_k)
                                  \ \mid\ JP                    \tag{1}
\]
of degree \(2k+1\). These derivative multiplicities
use only the actual distinct clocks and strict cut.

For the fourth failure first take \(H\in P_2\),
so \(g=6\) and \(\deg P\le6\). If \(n_{j_4}\le r+1\),
the true \(F_6=U+wP_{r-1}\) restriction imposes
at most one condition; at least two independent \(H\)'s
have actual grade-six corrections. Their discrepancy
classes are independent modulo \(\mathcal G\) by (1),
since \(\deg JP\le7<9\).
But \((F_7+\mathcal G)/\mathcal G\) has rank one by
the true \(F_7\) formula and the terminal read of \(f\).
This proves \(n_{j_4}\ge r+2\).

Next suppose the actual \(\dim E_8=16\).
The [terminal alias rank](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade)
gives \(f_8=11\). The true clock advance of \(F_7\)
contains \(U+wP_{r+1}\subset F_8\cap\mathcal G\) of
rank \((7-r)+(r+2)=9\), since \(N=r+q\ge r+2\).
So \((F_8+\mathcal G)/\mathcal G\) has dimension at most
two. If \(n_{j_4}\le r+2\), use \(H\in P_3\) and
the true grade-seven correctors \(U+wP_r\subset F_7\).
Their projected deficiency is at most one, so
there are at least three independent corrections.
Their actual degree-eight discrepancy classes are
independent by (1), since \(\deg JP\le8<9\).
This contradiction proves \(n_{j_4}\ge r+3\).
In particular \(q=2\) at that rank is impossible.

These are the only possible eighth ranks: on the dual
side the actual \(E_6+CE_6+C^2E_6\subset E_8\) has
annihilator of dimension three, namely \(K\) at
\(q=2\) and \(K+\mathbb R s\) at \(q=3\).
Indeed these are the rows in \(W\) whose first two
clock marks stay in \(W\), by the effective-label
degree comparison. The true \(L_3\) has rank at least
two by strict backward growth from protected \(h\ne0\)
and kills \(E_8\), so \(16\le\dim E_8\le17\).
Thus a neutral \(q=2\) survivor has rank seventeen
and all \(N=r+2\) head features visible before \(j_4\).

This is written exact rank and original-prefix chronology.
No particular forward head length or status of the quadratic
defect was used. No scalar arithmetic, native theorem, tableau
deletion, or new unrestricted stage bound is claimed.
The real interval remains **19–21**.
