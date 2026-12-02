# The protected solitary five-head chart cannot have eighth rank sixteen

**Result.** No real strict nineteen-stage ordinary rooted
order-twelve ERK tableau has all the actual flags
\[
 \begin{gathered}
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\qquad
 (\dim L_4,\dim L_5;r,q)=(4,5;5,3),\\
 d=Ac-c^2/2\in U,\qquad \dim E_8=16 .
 \end{gathered}
\]
This removes the previously open ninth-rank-eighteen
case without assuming any particular support of the
second adjoint, distinct redundancy clocks, literal
peer equality, or nonzero individual redundancy scores.
The proof uses only the displayed flags, so it can
also be used in the already excluded ninth-rank-seventeen
case. It makes no unrestricted width-nineteen claim.

Use rooted grade (size minus one), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), and the invariant primal and adjoint cores
\(U,K\) and actual carriers \(\mathcal G,\mathcal H\) of the
[neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md).
In particular \(\dim K=2\), and
\[
 \operatorname{Ann}(E_8)=K+\mathbb Rs,\qquad
 L_4=\operatorname{Ann}(E_7)=K+sP_1(Y),\qquad L_5=K+sP_2(Y).
                                                               \tag{1}
\]
Indeed the second clock spread has eighth rank sixteen
with the displayed annihilator, and the given rank
means it is all of \(E_8\). The last two rows are the
true protected dual flag. The
[stage-sixteen exit](../erk12-nineteen-five-head-three-adjoint-stage-sixteen-exit/README.md)
uses only this eighth rank and these flags to give
fourth positive fixed failure at physical 15, fifth
at \(m=16\) or \(17\), and actual redundant local reads
at the other index \(j\) and at 18. The first fifteen
physical local reads are independent, all eight
effective heads have appeared before the fourth,
and 19 is the unit-terminal.

## 1. Genuine deflating marks and a causal retained comparison

Choose actual normalized same-clock predecessor rows
\(r_j,r_{18}\in K\), with coefficient one at their own
omitted positions and only earlier same-clock proxies.
If those positions have the same clock, subtract the
actual \(j\) component of \(r_{18}\) times \(r_j\)
so the earlier proxies use only retained coordinates.
These rows still form a basis of \(K\); they are
the two actual local redundancies. Delete those
positions with \(\pi\) and fill from earlier retained
coordinates by \(\iota\) onto \(\mathcal H=K^\perp\).
The inverse lift on the retained coordinates is
unique by dimension, respects the diagonal clock,
and \(\pi A\iota\) is strict: every replaced precursor
was itself earlier than the receiver and is filled
from yet earlier coordinates. No rooted order is
asserted for the retained comparison.

Let \(b^*\) be the true fixed-failure score of the
[reflected detector](../erk12-nineteen-neutral-reverse-failure-detector/README.md),
supported on each fixed fibre through its physical
failure and at the endpoints only at 1 and 19.
To obtain a retained-supported row \(\bar b\), replace
\(b^*\) by \(b^*-b^*_j r_j\) if needed; its 18-read
is already zero. This preserves its restriction to
\(\mathcal H\), so \(\bar b-b\in K\), and preserves
all the support cutoffs. In particular if \(b^*_j\ne0\)
then \(j<m\) lies on the fifth clock, and earlier
same-clock proxies do not alter that fifth score
at \(m\). Replace \(s\) by the representative
with zero \(j,18\) reads by subtracting its actual
\(K\)-components. It has the same subspaces in (1),
and \(s_{19}=0\) because the actual terminal axis
lies in \(E_6\). The fixed detectors at the fifth
and fourth ensure genuine \(s_m,s_{15}\ne0\):
their localized columns have nonzero \(s\)-read,
start at their respective stages, and the later
retained clocks with nonzero \(s\)-read are distinct.
Write \(\mu=\bar b_m/s_m\), \(\beta=\bar b/\mu\);
the score ratios \(\beta_i/s_i\) at \(m,15\) are
\(1,R\) with \(R\ne0\).

Let \(u=Y_m>0\), \(D=Y/u\) and \(A_{\rm f}=\pi(A/u)\iota\)
on retained coordinates. Put \(w=Y_{15}/u\); the reverse
tail begins at clocks \(1,w\) after the marked-zero
terminal. For \(P\in XP_3\) define its true normalized
defect on the comparison by
\[
                 \beta P(D)A_{\rm f}-\beta(JP)(D)=s L_P(D).
                                                               \tag{2}
\]
Here \(J\) is the primitive from zero; the original
primitive of the mark \(P(Y/u)\) is \(u(JP)(Y/u)\),
so dividing the matrix by \(u\) gives exactly (2).
Existence of \(L_P\) of degree at most two follows
from the original paid Fubini rows and (1). For the
correction \(\bar b-b\), a clock mark stays in \(K\);
its advance is in \(L_4\), not just \(L_5\):
\[
                       KA\subset\operatorname{Ann}(E_7)=L_4 ,
\]
because \(K\) kills \(E_8\) by (1) and the actual
\(AE_7\subset E_8\). Hence (2) has degree **at most
one for a degree-at-most-three \(P\)**: its ordinary
defect is a true cost-at-most-four row, and both
marked corrections stay in \(L_4\).
This argument is on the original annihilators and
does not require \(KA\subset K\).

The first fourteen actual local reads are independent
and the two invariant core features are already
seen through 5 by the
[solitary chronology](../erk12-nineteen-five-head-solitary-failure-chronology/README.md).
Thus original 14 is either the third fixed failure
or the newest head. A localized new head has pure
support on its actual fibre starting at that arrival,
zero \(\bar b\)-pool, and genuinely nonzero \(s\)-read:
its new local pure feature is the \(w^\xi\) feature
of the neutral census, modulo the already read
invariant core, which \(s\) kills on each fibre.
Here \(w^\xi\) denotes the localized primal head
of that census, not the numerical reflected clock \(w\).
There is exactly one such noncore head per numerical
clock. A new independent fixed direction on its
clock is the separate fixed-failure event.

## 2. Literal third at 14: the two original cubic tests transfer

Suppose 14 is the third fixed failure, with normalized
reflected clock \(z\), distinct from \(1,w\).
Its actual \(s_{14}\ne0\) by the third fixed detector
and distinct later retained clocks; let its ratio
be \(Z\ne0\). For every \(P\in XP_3\), let \(I_P\)
be the quadratic interpolant on \(1,w,z\) of
\(JP(1),RJP(w),ZJP(z)\). Let \(\lambda_z\) be the
quadratic cardinal at \(z\), and \(t=s_{15}
(A_{\rm f})_{15,14}/s_{14}\) the actual normalized
third-to-fourth coupling. This tap may vanish.

By (1), \(sA_{\rm f}\) and \(s(D-I)A_{\rm f}\), as
restrictions of the original rows, each have
degree-at-most-two head polynomial: \(s,sD\in L_4\),
so both advance to \(L_5\). The latter advance is
supported on the retained indices through original
14: the mark kills \(m\), \(s_{19}=0\), and the next
latest retained read is 15. Therefore its head
polynomial has roots at \(1,w\) by the nonzero
literal \(s\)-reads there. Its value at \(z\) is
\((w-1)t\) after dividing by \(s_{14}\), by the true
two preceding recipients and the root at 1. Hence
\[
                        s(D-I)A_{\rm f}
                                  =s(w-1)t\lambda_z(D).        \tag{3}
\]

For each \(P\in XP_3\), the true row
\[
            (\beta P(D)-P(1)s)A_{\rm f}-\beta(JP)(D)
\]
has head degree at most two by (2) and \(sA\in L_5\).
Its normalized head values at \(1,w\) are
\(-JP(1),-RJP(w)\), since the donor input at 1 is
exactly \(\rho_1P(1)-P(1)=0\).
The terminal is also zero in the input because
\(P(0)=0\), \(s_{19}=0\).
At the genuine \(z\) the only additional advancing
input is the original donor at \(w\), so the value
is \(-ZJP(z)+(RP(w)-P(1))t\).
It follows by ordinary three-clock interpolation that
its head polynomial is \(-I_P+(RP(w)-P(1))t\lambda_z\).

Now make the same strictly supported **test-only**
matrix correction as in the
[all-tap second case](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-second-thirteen-complete/README.md#1-the-actual-marked-equations-after-one-auxiliary-cancellation):
\[
                  A^\flat=A_{\rm f}-
                        (t/s_{15}) e_{15}s\lambda_z(D).
\]
It is strict since the updated row 15 only sees
earlier retained columns: the formula is zero at
15 and \(m\) by the cardinal, and at 19 by \(s_{19}=0\).
By the just-proved interpolation and (3) this gives
the full pair of equations on the true retained
tests
\[
 (\beta P(D)-P(1)s)A^\flat=\beta(JP)(D)-sI_P(D)
                   \quad(P\in XP_3),\qquad
                         s(D-I)A^\flat=0.                     \tag{4}
\]
This derivation uses **no** particular \(h\)-support,
ordinary weight at a redundancy, or rank-seventeen
identity.

When the original third is 14, original 13 is the
second fixed failure or a new head. If it is the
second, 12 is the first fixed failure or a new head;
if it is a new head, 12 is the second fixed failure
or another new head (the original third-failure
cutoff and independent feature counts give the same
cases as in the cited proofs). All requisite fixed
detectors and localized pure candidates are actual
ones with the support and nonzero \(s\)-reads of §1.
Their original \(\bar b\) pools are exactly the same
fixed scores and zero pure pools as in those proofs.
Thus the final three/four-donor equations and arithmetic
use (4) with their exact physical chronologies and
apply verbatim, as scalar implications, without any
rank assumption of those outer theorems:
* [second-at-13, §§2–4](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-second-thirteen-complete/README.md#2-a-genuine-cubic-pencil-at-the-literal-second-failure);
* [head-at-13, §§1–4](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-head-thirteen-complete/README.md#1-the-actual-13-head-forces-one-signed-sum),
  using only (4), not its previous flag derivation.

Those original exact tests check every algebraic root
of the two cubic necessities with unit leading
coefficients and guarded pivots. This excludes
physical third 14 at eighth rank sixteen.

## 3. Newest head at 14: a common root forces an impossible fixed ratio

Now suppose 14 is the newest head, at actual normalized
reflected clock \(x\). Set
\[
                         B(X)=X(X-1)(X-w),\qquad F(X)=XB(X).
\]
The auxiliary weighted rows \(\bar b B(D)\) and
\(\bar b F(D)\) are supported through the actual third
fixed failure strictly before 14: both marks kill the
fourth and fifth, and the unit. Thus their strict
advancing reads on the head comparison supported from
14 are zero. Their primitive reads also vanish, since
the head has zero \(\bar b\)-pool at a single clock.
Its \(s\)-read is genuinely nonzero, so (2) gives
\[
                              L_B(x)=L_F(x)=0 .
\]
Here \(L_B\) has degree at most one by the \(KA\subset L_4\)
step of §1, whereas \(L_F\) has degree at most two.
At the true fifth and fourth donors, their read
values are
\[
 \begin{aligned}
 L_B(1)&=-JB(1), & L_B(w)&=-R JB(w),\\
 L_F(1)&=-JF(1), & L_F(w)&=-R JF(w).
 \end{aligned}
\]
The advances are zero by strictness and the same
terminal/fifth polynomial roots. The primitive guard
\(JB(1)JB(w)\ne0\) is checked below. Thus \(L_B\) is
an actual nonzero affine with sole root \(x\),
which differs from \(1,w\).

The actual third is at 12 or 13 by its already-proved
cutoff and the fact that 14 is a head. If it were at
12, then 13 is another new head: no redundancy,
core direction or other fixed failure occupies it.
By §1 this new pure head is on a different numerical
clock from the one at 14, because each clock's
single noncore pure direction can be revealed only
once and both invariant directions are already
seen through 5. The same \(\bar b B(D)\) has support
through 12 and zero advancing evaluation on that
head's localized pure vector starting at 13.
Its primitive pool is zero and its \(s\)-read
nonzero, so that clock would be a second distinct
root of \(L_B\). This is impossible. Therefore
physical 13 is the third fixed failure.

Let \(z=Y_{13}/u\), positive and distinct from \(1,w\).
Its actual localized fixed detector supported from
13 has nonzero \(s\)-read and nonzero \(\bar b\)-pool.
Both marked rows still end at this very failure,
so their advancing evaluations on its localized
column vanish. With its pooled ratio \(\rho\ne0\),
(2) gives \(L_B(z)=-\rho JB(z),\
L_F(z)=-\rho JF(z)\). This does not need \(s_{13}\)
as a literal coefficient; it uses the original
localized detector. As \(JB(z)\ne0\), also \(z\ne x\).

The common real root \(x\) and degrees of \(L_B,L_F\)
make \(L_F/L_B\) a polynomial of degree at most one.
Its values at \(1,w,z\) are exactly the corresponding
\(JF/JB\), with all primitive denominators guarded.
Thus \(JF(z)/JB(z)\) must lie in the affine interpolation
of the other two quotients. Multiplying its denominators
gives
\[
 (w-1)JF(z)JB(1)JB(w)
       -JB(z)\{JB(1)JF(w)(z-1)-JB(w)JF(1)(z-w)\}=0 .           \tag{5}
\]
No free numerical head clock survives in (5).
For verification the cleared left side is
\[
 -\frac{w^3z^2(z-w)(w-1)(z-1)
                 (w^2z+w^2-4wz+w+z)}{1440}.
\]
This identity follows directly from
\(JB(t)=t^2(3t^2-4(w+1)t+6w)/12\) and
\(JF(t)=t^3(12t^2-15(w+1)t+20w)/60\).

[replay.py](replay.py) checks the primitive guards
\(JB(1)JB(w)JB(z)\) and (5) at all 60 ordered triples
of distinct reflected fixed interior roots, before
division by their fifth clock \(u\).
The respective products (left side of (5), guards)
are \((164,1333)\bmod1373\) and \((536,289)\bmod1489\).
Every factor is checked nonzero. At a place over
either split prime in the original fixed quintic's
splitting field, 132 and \(u\) are units, all five
roots are integral, and the five reductions are
distinct. Reflection preserves their set, and all
rational primitive denominators are prime units.
Thus any original vanishing guard or cleared gate
would give a checked zero, a contradiction.
Neither the real \(x\) nor a tableau coefficient
has been reduced.

This excludes the remaining newest-head case.
The argument combines original rank/strictness
proofs, two previously exact cubic replays, and the
new standalone fixed ratio arithmetic; it is not
a native Lean endpoint theorem.
