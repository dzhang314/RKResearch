# Real DIRK14 M6 (1,2): the lone zero-weight tail raw needs a true cubic and two later proper receivers

**Exact scope.** The original real width-19 order-14 DIRK chart
and no-late hypotheses are those of the
[exact tail rank proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-tail-rank/README.md),
covering both-proper and origin-shared \(h=e=2\) with actual
\(\theta\) distinct. Assume actual \(i_3=14\), so the rows
from \(i_3\) onward are four weighted proper positions, the
literal terminal, and exactly one additional physical raw
\(j\) (necessarily at \(\theta\)). Assume **the original raw**
\(b_j=0\), not only a zero pool. Then \(d_j\ne0\), and at least
two actual later proper ordinary receivers exist, so the extra
raw is \(15\) or \(16\). Their genuine outgoing taps are as
specified below. No exclusion of either surviving placement
or of an additional weighted raw is claimed.

## 1. Literal reverse column and deletion guards

Use \(y_i=1-c_i\) and \(N=A^{\mathsf T}\) in forward
coordinates. Normalize the true cubic adjoint as
\[
       d^\sharp=N(by^2)-by^3/3,\qquad
       D_4^\sharp=N(by^3)-by^4/4 .
\]
The nonzero \(d^\sharp\) is a scalar multiple of the
actual \(d\) line. The genuine flags give
\(N b=by,\ N(by)=by^2/2,\ D_4^\sharp=d^\sharp L_4(y)\)
for an actual \(L_4\in P_1\), since \(M_4=dP_1\).
No nonzero ordinary weight is inferred from nonzero
\(d\) or vice versa.

All rows physically later than \(j\) are actual proper
ordinary-live rows and the literal terminal, with
nonzero original \(b\). Their \(y_i\) values are
distinct: each proper weighted label occurs exactly
once in this part of the literal tail, and the terminal
has \(y=0\). Put \(g_i=b_i A_{ij}\) on just these
actual receivers. Since \(b_j=0\), no diagonal term
is used in the four scalar reverse moments:
\[
       \sum g_i=0,\qquad \sum y_i g_i=0,\qquad
       \sum y_i^2 g_i=d^\sharp_j,\qquad
       \sum y_i^3 g_i=d^\sharp_j L_4(y_j).
\]
There are at most three proper receivers besides
terminal, because \(j>i_3\).

If \(d^\sharp_j=0\), the four equations are homogeneous
and their distinct-site Vandermonde restriction forces
all \(g_i=0\). If at most one proper receiver is later,
the first two equations alone likewise do so. In
either case \(A_{ij}=0\) for all \(i>j\) because each
actual \(b_i\ne0\). Every above-diagonal entry of
that column was already zero. Removing the raw \(j\)
thus changes no retained stage expression: by induction
on rooted stage vectors, any retained unary \(A\)-advance
uses only the retained columns, and componentwise
products preserve their retained values. The retained
ordinary sum is unchanged because \(b_j=0\).
This is a literal lower triangular order-14 tableau of
width eighteen, contradicting the unconditional real
width-19 floor (pinned Lean theorem
\(\texttt{RKCert.Paired.dirk_order14_charZero_field}\)).
It applies even if the extra clock equals 1 or a
previous proper clock. No row or live column is
silently pooled. Therefore \(d_j\ne0\) and there are
two or three actual later proper receivers, giving
exactly the two stated physical positions.

## 2. Exact taps on the surviving placements

Write \(d_0=d^\sharp_j\ne0\).
If the two later proper reverse clocks are \(a,b\)
(here these letters denote nonzero reflected clocks,
not the two original shared forward labels), their
weighted taps, and the literal terminal weighted tap,
are exactly
\[
   g_a=\frac{d_0}{a(a-b)},\qquad
   g_b=\frac{d_0}{b(b-a)},\qquad
   g_{\mathrm{term}}=\frac{d_0}{ab}.
\]
Indeed the two proper \(g_i y_i\) satisfy zero sum
and first moment \(d_0\); the terminal term then
comes from the degree-zero moment. All divisors are
nonzero since the actual labels are proper and distinct.
The cubic scalar moment becomes
\(d_0(a+b)\), so the actual affine adjoint must obey
\(L_4(y_j)=a+b\) at the extra raw. All three actual
outgoing taps are therefore nonzero in the two-receiver
case.

If the three later proper reflected clocks form
\(T=\{a,b,c\}\), put \(\lambda=L_4(y_j)\).
Then the three proper weighted taps are exactly
\[
       g_t=
       \frac{d_0\,(\lambda-\sum_{v\in T\setminus\{t\}}v)}
                 {\,t\prod_{v\in T\setminus\{t\}}(t-v)}
                    \quad(t\in T),
       \qquad
       g_{\mathrm{term}}=-\sum_{t\in T}g_t .
\]
This is interpolation by the literal quadratic
cardinals on \(T\): the functional given by
\(g_t t\) has values \(0,d_0,d_0\lambda\) on
\(1,x,x^2\). The coefficient of \(x\) in each
cardinal is minus its two other clock values
times its leading coefficient. Hence at most
one proper receiver tap can vanish, because
the three two-clock sums are distinct.
The physical \(A_{ij}\) are these exact \(g_i/b_i\),
not weights on a deflated or hypothetical array.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify the tail-rank parent and the immutable
unconditional floor source. A short rational control
replays the explicit tap formulas against an independent
literal moment solve in two orders and at zero-tap
controls. No compiler or numerical fit is used.
