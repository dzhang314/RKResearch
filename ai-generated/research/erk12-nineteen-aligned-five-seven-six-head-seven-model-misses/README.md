# Model-root misses in the last seven-off-core nonzero quadratic chart

**Result.** In the protected real strict width-nineteen
ordinary ERK12 aligned full-spread \((5,7)\) chart,
with true \((\dim L_4,\dim L_5)=(4,5)\), \(r=6,q=2\),
and \(d\notin U\), the residual \(N_{\rm off}=7\)
cannot have even one model-root miss. Together
with the
[both-nonmodel seven-label transfer](../erk12-nineteen-aligned-five-seven-six-head-seven-both-nonmodel/README.md)
this completes the nonzero-quadratic-head case
for all \(r=6\), as recorded in
[DISPATCH.md](DISPATCH.md). The solitary
\(d\in U\) in smaller dual lengths is separate.
The unrestricted real interval remains **19–21**.

Use the original residual of the
[eight-off-core proof](../erk12-nineteen-aligned-five-seven-six-head-eight-offcore-mixed/README.md).
The two distinct nonzero missed numerical labels
are the off-core root \(a\) of the linear coefficient
of \(d\), and the invariant clock \(\lambda\), both
before the first actual nonzero honest row.
The six remaining off-core active labels are
dirty. Original grades are rooted size minus one.
The genuine spaces and marker are
\[
\begin{gathered}
 F_6=U+wP_5(C)=F_5+CF_5,\quad \dim U=1,\qquad
 F_7=U+wP_6(C)+\mathbb R(JF)(c),\\
 W=L_5=K+sP_1(C),\quad K\subset L_4,\quad \dim K=3,\qquad
 BF_6\subset K,\\
 F(c)=e_{19}+u_0+wQ(c),\quad u_0\in U,\ Q\in P_5,\qquad F=XD .
\end{gathered}
\]
Here \(D\) is the fixed Jacobi factor, with
five simple interior roots \(\Xi\).
The physical \(U\) lies only at clock \(\lambda\).
An honest original row has every \(F_6\) read zero.
The genuine \(d^2=dP(c)\), \(0\ne P\in P_2\),
gives literal \(d_i=P(c_i)\) on every dirty read,
and at a missed clock \(P\) is nonzero.

The true \(F_5\) has a useful gauge, independently
of the model status of \(a\) and \(\lambda\).
Since \(dP_3\) has rank four on the six off-core
dirty labels, and \(F_5\) must see the off-core
miss, its additional actual direction is nonzero
there. Divide its nominal \(w\)-polynomial of
degree at most four by the linear \(R\) in
\(d=u_d+w R(c)\); subtract the resulting
actual \(dP_3\) direction. Its constant
remainder is nonzero at \(a\).
As in the both-nonmodel transfer, change the
head gauge by \(U\) and rescale, to have
\[
       d=u_d+wR(c),\quad R=X-a,\quad
       F_5=dP_3+\mathbb R w .
\]
At any missed row at the invariant clock
this \(w\) is nonzero, since otherwise
\(F_5\) and its full spread \(F_6\)
would both vanish.

## 1. Local ranks and actual two-class or three-class reads

The sum of original physical fibre ranks of \(E_6\)
is \(16=7+9\); hence the rank allowance of nine
extra reads in the off-core proof is saturated.
If \(\lambda\) is fixed, its full fibre has rank
three, and each other fixed clock earns its one
extra read. If it is not fixed, its full fibre
has rank two and all seven fixed clocks earn
their extras. At fixed nonunit model root
\(\lambda\), the rank three of \(1,U,w\)
forces \(u_0=0\) and \(Q(\lambda)=0\)
from the literal marker \(0=u_0+wQ(\lambda)\)
there. If \(a\) is also a model root, its
actual off-core active marker forces \(Q(a)=0\).
Those two fit roots and the six off-core
dirty roots give eight roots of \(FR-PQ\)
in degree at most seven. The already paid
[exact-fit exit](../erk12-nineteen-aligned-five-seven-six-head-smaller-adjoint-quadratic/README.md)
therefore excludes this branch.

It remains exactly one model-root missed
label \(\alpha\in\Xi\), and one other
nonmodel missed label \(z\).
At all fixed labels other than \(\alpha\)
there is a true honest physical read:
positive fixed pools were earned, and
the saturated extra read is honest
because the nonzero off-core \(w\)
amplitude is uniform except at a
possible model bad fibre.
The numerical unit has exactly one honest
row, the literal terminal (its actual E6
axis distinguishes it). The
nonmodel missed label, whichever it is,
can still be the numerical unit.
Let \(x_1,x_2,x_3,x_4\)
be the other four honest interior
labels in first-honest physical order.

There are two different settings for \(\alpha\).

* **\(\alpha=a\), invariant clock nonmodel.**
  On the actual invariant fibre away from the
  literal terminal, its marker constant
  \(F(\lambda)\ne0\) lies in \(\langle U,w\rangle\).
  This old fibre has rank exactly two:
  if nonfixed, by saturation; if \(\lambda=1\),
  its full rank is three with one honest
  terminal and its old part has rank at most
  two by the marker, hence exactly two.
  All old \(\lambda\) rows are nonhonest.
  There are both dirty and missed \(d\)-values
  there: \(d\) cannot be identically zero
  at this rank (it would make \(U,w\)
  proportional, using \(R(\lambda)\ne0\)),
  and a missed row is actual.
  Thus \(1,d\) span that two-read room
  and \(w\) is uniform within each
  of its two classes.
  At \(\alpha\), which is off-core, all
  rows have \(d=0\) and the local
  rank is two, so two distinct actual
  \(w\)-amplitudes occur eventually.

* **\(\alpha=\lambda\), invariant clock model root.**
  Here \(u_d\ne0\), since at the actual
  missed \(d=0\) row \(w\ne0\)
  and \(R(\lambda)\ne0\).
  Thus \(U=\mathbb R u_d\) and
  the local rank-three room is
  \(\langle1,d,w\rangle\).
  There must be a dirty class as well
  as the missed class, as \(d=0\)
  identically would force rank at most
  two. Its dirty amplitude is uniform
  by an actual rooted calculation:
  \(k=w\odot(P(c)-d)\in F_7\)
  is terminal-zero, and at the six
  off-core dirty labels its \(w\)
  coefficient (degree at most six)
  vanishes. Its off-core miss is
  nonzero. Therefore
  \(k=u_k+\kappa w H_{\rm d}(c)\)
  for the monic six-dirty hull
  \(H_{\rm d}\), with \(\kappa\ne0\)
  and \(u_k=\chi u_d\).
  At \(\lambda\) this is
  \[
        k_i=\chi d_i+
                  (\kappa H_{\rm d}(\lambda)-\chi R(\lambda))w_i .
  \]
  A missed row has \(d_i=0,w_i\ne0\),
  so the last coefficient equals
  \(P(\lambda)\).
  At each actual dirty row
  \(0=k_i=\chi P(\lambda)+P(\lambda)w_i\);
  hence every dirty row there has
  \(w_i=-\chi\). Since the full local
  rank is three, the actual clean
  class \(d=0\) must have at least
  two **different** \(w\)-amplitudes.
  The first of those may be nonzero
  and the second may be zero;
  no sign or timing is assumed.

In both settings call the original
rows at \(\alpha\) with \(d=0\)
its **clean class**. For the off-core
\(\alpha\) this is the whole fibre;
for the invariant \(\alpha\)
it need not be. On the clean class
a true pure through grade six,
or the \(U+wP_6\) part through seven,
has only a single \(w\) read at that
clock: \(U\) is absent off-core,
and at the invariant class
\(u_d=-R(\lambda)w\) by \(d=0\).
The first clean \(\alpha\) read
has nonzero \(w_{\rm e}\),
since an honest \(w=0\) peer
before the first active miss
would contradict the original
two-missed chronology.
Only the change of that actual
clean amplitude is timed below.

## 2. The same actual fixed rows and the early-completion exit

On every normal fixed clock
other than \(\alpha\) move the
fixed ordinary pool \(\omega_\xi\)
to its earliest honest
physical representative,
as a row correction in \(K\).
Indeed at an off-core normal label
the actual nonzero \(w\) is uniform
and \(Bw\in K\), so its ordinary
pool on active peers is zero.
At a nonmodel invariant
\(\lambda\) the old ordinary
pool is zero, including
\(\lambda=1\), since at unit
the fixed total
\(\omega_1=\int_0^1F=1/42\)
is exactly the literal
terminal weight. The old row
there kills \(1,U,w\) locally
by this pool and
\(BF_6\subset K\), and hence
belongs to \(K\).
At \(\alpha\) replace its
ordinary coefficient pool
by two actual **clean**
different-amplitude peers,
with coefficients chosen to
give the same scalar pool
and zero \(w\)-pool.
Their \(d\)-pool vanishes
automatically (each \(d_i=0\)),
matching the original true
zero local \(bd\).
Thus the row correction is
in \(K\) on \(\alpha\)
as well, killing \(1,w\)
in the off-core setting,
or \(1,d,w\) in the
invariant setting.
No primal scattering or
ordinary adjoint tableau
is assumed.

Projection of \(K\) on the
normal honest subsets is
zero as in the prior proofs:
off-core the actual two
features are \(1,w\) with
uniform active values,
and if a nonmodel
invariant unit is present
its only honest coordinate
is literal terminal,
annihilated by \(W\).
The true Fubini relation
for the new row
\(\widetilde b f(Y)A-\widetilde b Jf(Y)\in W\)
for \(f\in P_4\) is paid by
\(K A\subset W\) and the
same genuine scalar model.
The normal projected
error is \(\mu P_1\),
with \(\mu\) the actual
pooled \(s\)-reads on
normal honest subsets.
Fixed normal source
representatives are
strict chronology
as before. When
\(f(1-\alpha)=0\)
the two \(\alpha\)
sources vanish
wherever they are.
Consequently the
whole
[late-safe masked reflected fit](../erk12-nineteen-aligned-five-seven-maximal-nine-model-late-family/README.md#1-mask-the-exceptional-fibre-in-the-original-reflected-tests)
applies with the
same \(\mu\) and fixed
\(r_j\).
The actual
\(R_*(C)(P(c)-d)\),
\(R_*=(X-a)(X-\lambda)\),
clears both entire
missed fibres and all
dirty rows. Thus its
true grade-four model
\(G_0=R_*P\), its
two grade-six marks,
and the first-honest
primitive give exactly
the original
\(\mu_\xi G_0(\xi)=\tau/H_5'(\xi)\)
five-site kernel,
\(G_0(\alpha)=0\),
\(J[XG_0](x_1)=0\),
and the same
\(\sum_{j=2}^4 r_j G_0(x_j)=0\).
All lower scalar
tests in what follows
therefore have the
same fixed operands.

Suppose two distinct clean
\(\alpha\)-amplitudes
have actually appeared
before first normal \(x_2\).
There is a genuine E6
model room of dimension
at least five with the
following actual clears:

* For off-core \(\alpha\),
  clear the six other
  off-core active labels
  and the two nonhonest
  invariant \(\lambda\)
  features, and require
  a constant read on
  the \(\alpha\) fibre
  (one more equation).
* For invariant \(\alpha\),
  clear the seven
  off-core active labels,
  clear the one uniform
  dirty \(\alpha\) class,
  and require constant
  read across clean
  \(\alpha\) (one more
  equation on the local
  \(w\) coefficient).

Each imposes at most
nine equations on E6.
The scalar model is
injective there: a pure
vanishing off the
exceptional clean class
and constant on that
class with two differing
\(w\) values must be zero.
At that class the
actual constant read is
the scalar \(p(\alpha)\)
because \(d=0\) there.
Both selected original
clean \(\alpha\) reads,
and the first two
normal honest reads,
have zero strict advances
for any such \(p\) anchored
at \(0,\alpha,x_1,1\).
At the two different
clean \(\alpha\) amplitudes
the \(U+wP_6\) part of the
genuine F7 error is a
single \(w\) read, so
the same multiplicity
argument gives the true
supported model
\[
               T'=\partial_X[X^2(X-\alpha)^2(X-x_1)^2(X-x_2)] .
\]
This derivative is zero
on the entire exceptional
clean class by \(T'(\alpha)=0\),
and all dirty or
other nonhonest reads
remain cleared.
Move the fixed \(\alpha\)
output pool to the two
selected **early** clean
peers: they are before
the first \(x_2\), hence
make no reflected
advance at
\(x_2,x_3,x_4\).
This is exactly the
[early model-bad closure](../erk12-nineteen-aligned-five-seven-maximal-nine-model-early/README.md):
its last-three \(\mu\)
ratios, fixed quartic,
and both first-bad
primitive Sylvester
certificates all have
the same operands.
This early branch is
therefore impossible.

## 3. The delayed cut with the actual pure-kernel debit

Otherwise the first different **clean**
\(\alpha\) amplitude
occurs after \(x_2\).
Take the cut to be the
earlier physical event
of that changed read
and the first honest
\(x_3\), and write
\(\gamma=\alpha\) or
\(x_3\) for its label.
All clean \(\alpha\)
predecessors of the
cut have the same
nonzero \(w_{\rm e}\),
so \(x_1\) is the true
first nonzero honest
clock in this branch.

Before \(x_1\) there are
at least five distinct
dirty numerical labels.
Indeed the four genuine
\(A(C^j d)\) tests,
\(0\le j\le3\),
vanish at this honest
receiver. If at most four
dirty labels occurred,
Vandermonde would kill
their tap aggregates.
The only nonzero clean
donors would be the two
actual missed labels,
so the true degree-five
primitive of
\(X(X-a)^2(X-\lambda)^2\)
would be zero, impossible
at \(x_1>0\).
At most one dirty label
is the invariant clock,
and the off-core miss
is also already present.
Thus at least five distinct
off-core active labels
precede the cut.

Let \(n\) be the number of
off-core active labels seen
strictly before the cut;
\(5\le n\le7\).
At invariant clock
\(\lambda\), let \(r_0\)
be the number of its
two earlier active classes
already represented
(its missed class and its
uniform dirty class).
In the off-core model
setting that is the two
old nonhonest classes
of the nonmodel \(\lambda\).
In the invariant model
setting it is the old
uniform clean plus the
uniform dirty class if
present. Thus
\(1\le r_0\le2\).
The missed \(\lambda\)
row is always present.
Up to this cut, all
same-clock physical
heads in a specified
class have the same
E6 read, so clearing
all nonhonest
predecessors costs at
most \(m=n+r_0\)
numerical equations.

Unlike the maximal-primal
proof, the pure-kernel
charge at this cut
must be checked.
For a killed pure
\(u+wS(c)\) with
\(S\in P_5\),
the \(n\) real
off-core labels force
\(S\) zero there,
leaving at most
\(\max(0,6-n)\)
dimensions.
At the present
missed \(\lambda\)
row the genuine
\(u_d\) read is
\(-R(\lambda)w_i\ne0\),
so this fixes the
\(U\) coefficient
from \(S(\lambda)\).
If both \(\lambda\)
classes are present,
the two actual
\(u_d,w\) reads
have nonzero determinant:
using a missed
\(w_{\rm M}\ne0\)
and any dirty \(w_{\rm D}\),
the \(d=0,P(\lambda)\)
relations give determinant
\(-P(\lambda)w_{\rm M}\)
in their indicated order.
Thus \(u=0,S(\lambda)=0\)
in that case, forcing
one additional polynomial
root. The pure kernel
therefore has dimension
at most
\[
                              \max(0,7-m).
\]
The grade-six model
room after clearing
the antecedent active
coordinates has dimension
at least
\(14-m-\max(0,7-m)\).
Anchor its models at
\(0,x_1,x_2\).
At first normal
\(x_1,x_2\) and the
chosen event the
actual strict advance
is zero for such a
profile. If the cut
is at changed clean
\(\alpha\), its first
clean \(w_{\rm e}\)
read also had
zero advance, and
the pair cancels
the pure error's
local \(w\)-part
as above.
The linear map
\(p\mapsto Jp+\lambda_0 JF\)
from this model room
is well defined
even with the pure
kernel present:
an original pure
lift difference
vanishes on strict
predecessors of
\(x_1,x_2\) and
the cut, so its
scale of \(JF\)
is zero. Indeed the
two honest reads
and chosen scalar
read show that
a scalar multiple
of \(JF\) would
have the same
seven-root
multiplicity
at \(0,x_1,x_2,\gamma\),
and \(JF\) cannot
be that polynomial
since its derivative
would have to be
proportional to
\(T'\), but
\((JF)'(\gamma)=F(\gamma)=0\)
and the root
\(\gamma\) of \(T\)
is simple.
With this,
the image has
dimension at most
one from the seven
roots with
multiplicity,
and the kernel at
most one
(\(p\) proportional
to \(F\)).
The domain is thus
at most two. For
\(m\le8\) the
lower bound after
the three anchors is
\(11-m-\max(0,7-m)\ge3\),
a contradiction.
Hence
\[
                              n=7,\qquad r_0=2 .
\]
All actual off-core
head labels and both
old invariant classes
have been cleared
before the cut, so
the pure kernel is
now zero.
With the actual
terminal model \(F\)
still available,
a non-F anchored
profile with \(p(1)=0\)
gives the real
grade-six \(T'\)
for
\(T=X^2(X-x_1)^2(X-x_2)^2(X-\gamma)\).

This actual \(T'\)
profile is zero off
the honest rows
and exceptional
clean \(\alpha\).
In particular all
dirty invariant
rows are zero:
their actual
same-clock reads
were uniform as
proved in Section 1,
and their
pre-cut class
was cleared.
At each clean
\(\alpha\) row
the read is
\(T'(\alpha)(1-w_i/w_{\rm e})\)
by the real one-\(w\)
local pure shape.
This includes any
late honest clean
stage without
treating it as an
earlier donor.
The \(s,sC\)
moments therefore
retain exactly
the actual
\(\alpha\) leakage
plus the two
normal terms
at \(x_3,x_4\).
This is the same
[delayed model-bad closure](../erk12-nineteen-aligned-five-seven-maximal-nine-model-delayed-close/README.md#2-the-original-later-leakage-on-alpha-cancels-in-a-ratio):
its ratio of two
honest \(\mu\) values,
the actual fixed
quartic from the
masked row, and
the two first-bad
primitive resultants
are unchanged.
They contradict
either \(\gamma\)
branch. The remaining
\(q=2,N_{\rm off}=7\)
model-root charts
are all excluded.

All exact arithmetic is reused from the two
named model-bad closures, with their original
scalar operands and guards verified above.
The pure-kernel debit and the local uniform
dirty-class argument are written transfers,
not assumptions of early amplitude completion.
