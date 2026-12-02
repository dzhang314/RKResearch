# Complete neutral three-adjoint exclusion by a causal comparison

**Result.** No real strict nineteen-stage ordinary rooted
ERK12 tableau satisfies all the original flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),\quad
 q=3,\quad BF_6\subset K .
\]
Here \(B=\operatorname{diag}(b)\), \(K\) is the invariant
part of \(W=L_5=\operatorname{Ann}(E_6)\), and
\(q=\dim(W/K)\). No actual eighth/ninth rank,
primal core reveal timing, ordinary weight sign, or
distinctness of physical stage clocks is assumed.
In particular, by automatic neutrality this removes
**every \(r\ge5,q=3\)** at these same protected flags.
The nonneutral smaller-\(r\) chart, other adjoint
ranks and the unrestricted width-nineteen question
remain separate. No earlier scoped proofs are changed.

## 1. Original detector chronology with silent core axes

Use \(C=\operatorname{diag}(c)\), \(Y=I-C\), and
grade equal to rooted size minus one. Let \(P_j\) denote
polynomials of degree at most \(j\).
In the
[neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md)
let \(U\) be the invariant core of \(F_6\),
\(r=\dim(F_6/U)\), \(\mathcal H=K^\perp\) the
local feature carrier, and \(\mathcal G\) its local
pure feature room. The exact rooms are
\[
 \dim\mathcal H=17,\quad W=K+sP_2(Y),\quad
 L_4=K+sP_1(Y),\quad \mathcal G=U+
           \operatorname{span}\{w^a:a\text{ effective}\}.
\]
Here the superscript denotes localization on an
actual numerical fibre. There are exactly \(N=r+3\)
effective pure heads. On each noncore pure reveal
one may take a local correction vector of that
clock supported from the reveal, with zero fixed
score pool and nonzero \(s\)-read. Only one head
can be revealed per numerical clock. The original
effective head count on a prefix and its rank
increment follow from the local feature formula,
not from a distinct-stage assumption.

The
[neutral fourth-failure theorem](../erk12-nineteen-neutral-fourth-failure-chronology/README.md)
gives eighth rank sixteen or seventeen. At rank
sixteen, its genuine grade-eight prefix test
forces \(n_{j_4}\ge r+3=N\), so **all** heads have
already appeared before the fourth positive fixed
failure. At rank seventeen the grade-seven test
gives \(n_{j_4}\ge r+2=N-1\), so either all or
all but one have appeared. No stronger head count
at rank seventeen is used. A head that remains
must occur before the literal terminal, which is
a fixed failure distinct from all pure reveals.

Retain the actual physical chronological rank
increments of \(\mathcal H\), remove its two
dependent reads, and fill them by earlier
same-clock proxies. This gives a strict
comparison \(\pi A\iota\) onto retained reads.
Choose the genuine \(b^*\) of the
[reflected detector](../erk12-nineteen-neutral-reverse-failure-detector/README.md),
with each fixed auxiliary score supported through
its own failure and endpoints only at original 1,19.
Its restriction \(\bar b=b^*\iota\), extended by
zero on dependent reads, differs from \(b\) by
\(K\). Moving dependent reads only to earlier
same-clock coordinates preserves all these cutoff
properties and all genuine fixed detector pairings.
Likewise choose \(s\) supported on retained reads.

For any polynomial \(P\) of degree at most four
the original reflected \(b\)-primitive defect is
a genuine \(L_5\) row, and the change from \(b\)
to \(\bar b\) adds only advancing marks from
\(KA\subset L_5\) and nonadvancing marks in \(K\).
Also \(sA\) and \(sY A\) are both genuine \(L_5\)
rows since \(s,sY\in L_4\).
Thus all these advancing comparisons have the
appropriate head multiplier of degree at most two.
Both \(\bar b\) and \(s\) kill \(U\).
Use the
[earlier-to-later core-reader elimination](../erk12-nineteen-neutral-two-adjoint-affine-tail/README.md#2-make-every-genuine-core-pivot-individually-silent):
a lower unipotent matrix \(S\) commuting with
the diagonal clock makes the actual core pivots
coordinate axes. It conjugates the comparison,
transports both rows by \(S^{-1}\), and preserves
strictness, each actual localized column's first
physical support, and every fixed-score pairing
with the transported column. The required seeds
and their advances vanish individually on core
axes: the right sides of the two just-paid head
advance identities, as well as the \(P\)-score
identities, consist only of marks on \(s,\bar b\).
Consequently they restrict unchanged to the
noncore principal comparison. No rooted order
on a shortened tableau, nor any original
order-preserving shear, is asserted.

The first four **in reverse order** of the positive
fixed detectors (fifth through second in physical
order) have genuinely nonzero \(s\)-reads by the
reflected detector theorem. If a head's clock
equals any of these fixed clocks, that head
must have been visible **before** the corresponding
failure. The first positive fixed detector need
not have a nonzero \(s\)-read; its actual fixed
score pool is still nonzero and all its tests are
used projectively as in the
[first-failure erratum](../erk12-nineteen-five-head-three-adjoint-first-fixed-projective-erratum/README.md).

## 2. Exhaustive physical tail and one rank-one comparison correction

Among the noncore comparison indices omit the
literal terminal from the following order list:
\(s_{19}=0\) and its reflected clock is zero, so
it contributes no input to any upcoming mark
\(P\in XP_3\). Let \(u=Y_{j_5}>0\), normalize
\(D=Y/u\) and the strict comparison matrix
\(A_0\) by division by \(u\).
The fifth and fourth fixed clocks are \(1,w\);
write \(z\) for the third fixed clock and \(x\)
for the head in the indicated suffix. Here is
the full *reverse physical order* of the last
three noncore indices; core or dependent actual
rows need not be adjacent in the original.

| Heads before fourth | Last three noncore, latest first | Justification or collision guard |
| --- | --- | --- |
| All \(N\) | \(1,w,z\) (third fixed) | After fourth only fifth and terminal are available. The previous noncore is third fixed or a head. |
| All \(N\) | \(1,w,x\) (newest head) | Its genuine \(B_0\)-defect vanishes there and is nonzero at \(1,w\), as below. |
| \(N-1\) | \(1,x,w\) | Missing head between fourth and fifth. \(x=w\) contradicts the fourth detector; \(x=1\) is ruled out below. |
| \(N-1\) | \(x,1,w\) | Missing head after fifth. \(x=1,w\) contradicts the preceding-head requirement of those two fixed detectors. |

For the second row put \(B_0=X(X-1)(X-w)\) and
use the actual localized head starting at \(x\),
with zero \(\bar b\)-pool and nonzero \(s\)-read.
All later scores on the comparison are at
\(1,w,0\), where \(B_0\) vanishes. Thus the
quadratic head multiplier of the \(B_0\)-defect
vanishes at \(x\). It is nonzero at \(1,w\)
because both fixed detector pools and \(JB_0(1),
JB_0(w)\) are nonzero, the latter by the complete
[fixed q2 arithmetic](../erk12-nineteen-neutral-two-adjoint-affine-tail/README.md#4-two-impossible-fixed-gates).
This proves \(x\ne1,w\), even if those repeats
were initially allowed. In the third row,
if \(x=1\), use \(Q=X(X-1)\) instead.
The actual \(Q\)-marked advance is zero on the
localized head and on the fifth fixed detector
by strictness and the surviving score clocks
\(0,1\). At the head the primitive read is zero,
whereas at the fifth it is nonzero since
\(JQ(1)=-1/6\). Both \(s\)-reads are nonzero.
The same genuine \(Q\)-defect polynomial
cannot have those two values at 1. This excludes
the only potential collision in that row.
The head clock \(x=0\) is not excluded or needed
to be nonzero in any row.

The genuine fixed detector read \(s\ne0\) at
each of these fixed suffix positions implies
nonzero *literal comparison* \(s\) there, since
each starts at that position and no later noncore
row with nonzero \(s\)-read has its clock.
Similarly now the head's localized nonzero
\(s\)-read is literal at \(x\). The auxiliary
score at this literal head is zero because all
later fixed scores have other clocks, and the
endpoint weights are supported only at their
literal endpoints. Let \(\beta\) be the
transported \(\bar b\) divided by its ratio
to \(s\) at the fifth. Then the score ratios
at \(1,w\) are \(1,R\ne0\); a head \(x\)
in the suffix has ratio zero.

Write \(a_1,a_2,a_3\) for the three numerical
clocks of the selected suffix, and \(\rho_i\)
for their actual ratios, in the order shown.
They are pairwise distinct in each surviving
row. Use the advancing inputs
\[
       \beta P(D)-\rho_1P(a_1)s\quad(P\in XP_3),
                              \qquad s(D-a_1 I).
\]
Each kills the first suffix donor exactly.
Their actual advances have zero read at
\(a_1,a_2\) by strictness and the zero
terminal inputs. At \(a_3\), the only
possible nonzero advancing contribution
is from the **middle physical donor** at
\(a_2\); denote its actually normalized
tap by \(t=s_{a_2}(A_0)_{a_2,a_3}/s_{a_3}\).
The genuine defect of the first input after
subtracting \(\beta(JP)(D)\) has head
degree at most two, and its three measured
values are
\[
 -\rho_1JP(a_1),\qquad-\rho_2JP(a_2),\qquad
 -\rho_3JP(a_3)+(\rho_2P(a_2)-\rho_1P(a_1))t .
\]
The actual marked head advance has head
degree at most two with values \(0,0,(a_2-a_1)t\).

Let \(\lambda_{a_3}\) be the quadratic
cardinal at \(a_3\) among these three nodes.
Subtract the single rank-one matrix
\((t/s_{a_2})e_{a_2}s\lambda_{a_3}(D)\)
from \(A_0\), obtaining \(A^\flat\).
This test-only matrix is still strict:
the updated row is at the middle physical
donor, the subtracted read vanishes at its
own and the first suffix clock, and its
terminal value is zero because \(s_{19}=0\).
It cancels precisely the third measured
advance for all tests, including the head
mark. By quadratic interpolation, the true
transported comparisons therefore give
\[
 \begin{split}
  (\beta P(D)-\rho_1P(a_1)s)A^\flat
       &=\beta(JP)(D)-s I_P(D),\\
  s(D-a_1 I)A^\flat&=0 ,
 \end{split}                                                 \tag{1}
\]
with \(I_P=\operatorname{interp}_{a_1,a_2,a_3}
(\rho_1JP(a_1),\rho_2JP(a_2),\rho_3JP(a_3))\).
The matrix change asserts neither that the
original tap was zero nor any preservation
of order; it only uses these five exact
paid row identities.

On a transported localized candidate column \(e\)
whose first physical read is the receiver, each
advancing test in (1) is a sum from strictly
later comparison donors \(i\), with raw coefficient
\(s_i(A^\flat e)_i\) after factoring the donor's normalized
inputs. If \(se\ne0\), divide this equation by \(se\);
otherwise keep the homogeneous primitive read
\((\beta e)J-(se)I\). This relates the scalar
advancing coefficients below to the actual strict
comparison, even when a localized candidate has
later same-clock peers.

## 3. If the third fixed failure is in the suffix

For \(1,w,z\) the comparison identities
(1) are exactly the original input rows
of the
[all-tap second-at-13 cubic](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-second-thirteen-complete/README.md#2-a-genuine-cubic-pencil-at-the-literal-second-failure)
and
[all-tap new-head-at-13 cubic](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-head-thirteen-complete/README.md#1-the-actual-13-head-forces-one-signed-sum).
Here their rank/physical indices are replaced
only by the exact noncore chronological
comparison just constructed. The next
noncore read is second fixed or a new head.
If second fixed, the following read is
first fixed or a new head; if a new head,
the following read is second fixed or
another new head. These exhaust the
actual statuses by fixed failure order
and the noncore rank formula. Localized
columns for these candidate reads have
strict support starting at their respective
original reveal, and their true score and
head pairings are preserved by §1.
If the candidate is the first positive
fixed failure, use the homogeneous
\((\beta e)J-(se)I\) relation, not a ratio.
If it is another fixed detector or a
genuine new head, its \(s\)-read is nonzero.
The exact cubic receipts then apply
as scalar implications at the same fixed
clocks and with the same two freely
retained new-head alternatives. Both
are impossible; no earlier rank or shadow
guard from the outer proofs is imported.

## 4. If a genuine head is in the suffix

For the other three rows, the interpolation
nodes are \(1,w,x\) with ratios \(1,R,0\)
in that numerical listing, irrespective of
physical order. Define
\[
 \widetilde R=\frac{1-x}{w-x}R,\qquad
 I_P(t)=\frac{t-x}{1-x}
           \left(\frac{w-t}{w-1}JP(1)
                  +\widetilde R\frac{t-1}{w-1}JP(w)\right).
                                                               \tag{2}
\]
All denominators are nonzero by §2, and
\(\widetilde R\ne0\). The next noncore
read has to be a genuine new head or
the true third fixed failure. At each
of the three donors the \(B_0,XB_0\)
inputs of (1) are zero: both marks vanish
at \(1,w\), the head's score is zero,
and the subtracted first-donor term is
also zero in each order.
If the next read is another head at
clock \(y\), its nonzero \(s\)-read and
zero true score pool force
\(I_{B_0}(y)=I_{XB_0}(y)=0\).
It is another head, so \(y\ne x\) by
the original one-head-per-fibre count.
The two affine factors left after dividing
(2) by \((y-x)/(1-x)\) have no common root:
their endpoint coefficient determinant is
\(-\widetilde R w^3(w-1)^3/120\ne0\).
Hence the next noncore is the actual
third fixed failure at \(z\).

For its true localized detector the
score-to-head ratio \(Z\ne0\) exists.
If \(z=x\), the \(B_0\)-input is zero
on all later donors, so (1) gives
\(ZJB_0(z)=I_{B_0}(z)=0\),
contrary to the guarded \(JB_0(z)\ne0\)
for the actual distinct fixed triple
\(1,w,z\).
Thus \(z\ne x\), and set
\(\widetilde Z=Z(1-x)/(z-x)\).
For \(P=B_0,XB_0\), divide its two
zero-advance equations by \((z-x)/(1-x)\).
They become exactly the neutral q2
fixed ratio equations in \(\widetilde R,\widetilde Z\)
on nodes \(1,w,z\).

The genuine marked equation in (1)
now supplies an independent advancing
test. In orders \(1,w,x\) and \(1,x,w\),
the fifth donor gives zero input to
both test families. If \(t_w,t_x\)
are the actual taps from the indicated
donors to this localized fixed \(z\),
the marked equation gives
\((w-1)t_w+(x-1)t_x=0\).
The unmarked advance is then
\[
 (R P(w)-P(1))t_w-P(1)t_x
              =\frac{w-x}{1-x}(\widetilde R P(w)-P(1))t_w .
\]
In order \(x,1,w\) the head gives zero
input to both families. With the fifth
tap \(t_1\), the marked equation is
\((1-x)t_1+(w-x)t_w=0\), and the
unmarked advance \(P(1)t_1+R P(w)t_w\)
is exactly the same displayed expression.
Consequently the two true tests
\(P=X,X(X-1)\) after dividing their
right side by \((z-x)/(1-x)\) are
identical to the q2 last fixed test
up to one common scalar tap. Their
independent determinant is therefore
precisely the
[nonzero q2 fixed gate](../erk12-nineteen-neutral-two-adjoint-affine-tail/README.md#4-two-impossible-fixed-gates).
All its 60 oriented fixed triples
are already checked with exact guards.
No real \(x\), tap or unknown ratio
is needed in those finite checks.
This excludes all three head orders.

## 5. Scope and replay

Under the displayed protected ranks
and full spread, \(BF_6\subset W+WC
=K+sP_3(C)\).
The invariant part of this spread
is \(K\) by comparison on at least
five effective dual sites, so \(BU\subset K\).
If \(r\ge5\), a nonzero head multiplier
of \(Bw\) would overflow to degree four
within its first at most four marks,
which are all actual \(B F_6\) rows.
This is impossible at those five sites.
Thus \(BF_6\subset K\) is automatic for
\(r\ge5\), exactly as in the published
neutral census. For smaller \(r\) the
neutral premise is retained, not inferred.

The three pre-existing exact replays
used here are listed in [replay.sh](replay.sh).
They check both cubic systems and all
fixed q2 gates with their original exact
field guards. The present algebra and
chronology are written mathematics, not
a native Lean tableau exclusion.
The unrestricted real ERK12 interval
remains **19–21**.
