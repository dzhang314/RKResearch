# No true eight-row dense-five bank has only two size-six sources

Let \(A\) be a real strictly explicit eight-row Runge–Kutta
bank, \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\), and let
\(D:\mathbb R^8\to\mathcal P_4\) decode the true derivative
profiles through rooted size five to their exact models.
Then its actual size-six discrepancy polynomials span a
space of dimension **at least three**. The degree-five
bush term is counted in this rank. There is no sign,
nonzero-weight, terminal-stage, or clock-order hypothesis.
This is a forward-bank condition, not a 19-stage ERK12
lower bound. It explains why merely reducing the source
rank of the distinct two-contact \(F_8\) splice cannot save
a stage.

We first reduce the flag and the number of dirty labels.
The only potentially useful one-label low banks then have
an actual grade-six third source. The source-rank obstruction
with at least four dirty labels is shorter if one uses the
ordinary order-five stage floor.

## The actual defect flag

Normalize each true profile \(V_t\) to have model
\(X^{|t|-1}\), and let \(F_j\) span
\(V_t-c^{|t|-1}\) through size \(j\).
Write \(d=Ac-c^2/2,\ v=Ad,\ u=Av,\ G=Ac^3-c^4/4\).
The actual rooted operations give
\[
 AF_j,CF_j\subset F_{j+1},\quad d^2\in F_5,\quad
 Ac^2-c^3/3\in F_4,\quad
 G\in F_5,\quad Ac^4-c^5/5\in F_6.
\]
Here unary extension and adding a leaf preserve zero nominal
model, and two size-three defects can be multiplied by a
root sum of size five. The decoder kills \(F_5\), and its
kernel has dimension three because the five bush models
are independent. Also \(d\ne0\): a first nonzero physical
\(c_i\) cannot have \(Ac_i=c_i^2/2\), while \(c\ne0\) follows
from the size-two bush.

There is no plateau \(F_j=F_{j+1}\) for \(j=3,4\).
On such an invariant subspace \(K\supset d\), quotient by
\(K\), and choose a basis from the images of physical axes
by going from last coordinate to first and choosing a new
axis whenever it adds a dimension. In chronological order
on those basis axes, \(A\) remains strictly lower
triangular (it sends an axis into the suffix after it),
and \(C\) remains diagonal (each axis image is an
eigenvector). Then \(\bar c=\bar C\overline{\mathbf1}\)
and \(\bar A\bar c=\bar C\bar c/2\).
A first nonzero coordinate of \(\bar c\) has nonzero
eigenvalue and contradicts the latter equality.
Thus \(\bar c=0\), contradicting \(D(c)=X\) and \(D(K)=0\).
Since \(F_3=\mathbb R d\), we have \(\dim F_4=2\),
\(\dim F_5=3\). The true profiles through five span all
eight physical coordinates: the scalar powers through
degree four and \(F_5\) have direct sum by the decoder.
In particular no two rows have identical profiles through
size five, and \(c_2\ne0\). There are at least five
distinct physical clocks.

A dirty row is one with \(d_i\ne0\), and a dirty label is
its numerical clock. The source rank is
\(1+\dim F_6-\dim F_5\), since the size-six bush gives
the degree-five source and its differences to the other
actual sources span \(D(F_6)\). To prove the theorem it
suffices to exclude \(\dim F_6\le4\).

## At least three dirty labels

In this case \(F_5=d\mathcal P_2(C)\).
In particular \(d^2\in F_5\) forces \(d=P_d(c)\) on the
dirties, with a nonzero \(P_d\in\mathcal P_2\).
Any two dirty rows of equal clock then give identical
through-five profiles, which is forbidden. The clean
rows (where \(d=0\)) are truthful through five and have
distinct clocks among themselves.

With exactly three dirty labels, there are exactly three
dirty rows. No nonzero clean row can occur before physical
five, by the tall size-five tree; a zero-clock clean row
other than the origin would duplicate through five.
Thus the first four consist of the origin and the three
dirties, followed by two distinct nonzero clean rows.
On the first four the pure \(F_4\) space has rank two
(\(d,Cd\)), so true through-four profiles with their P3
models have joint rank six on the first five. There is a
nonzero nominal \(f\in\mathcal P_3\) whose true profile
combination is zero on these five: a zero-model
combination cannot supply the dependence since its pure
directions already inject on the first four.
At the origin and clean fifth clock \(p\), \(f=0\);
the truthful incoming fourth primitive at that fifth
also gives \(J_pf=0\), where \(J_xf=\int_0^x f\).
Therefore \(Jf\) is a nonzero multiple of
\(X^2(X-p)^2\). At the sixth clean row all its actual
predecessor data for this input vanish, which is
incompatible with a distinct nonzero clock. This case
needs no assumption on \(F_6\).

With at least four labels and \(\dim F_6\le4\),
Vandermonde gives \(F_6=d\mathcal P_3(C)\).
All clean rows are then truthful through size six.
There are at least three clean clocks where \(P_d\ne0\):
otherwise \(P_dU(c)=U(C)d\) for a nonzero \(U\in\mathcal P_2\)
zero at all those clean clocks contradicts \(D\).
In particular the first nonzero clean \(h\) exists. Its
literal incoming taps are an ordinary order-five output
at \(h\) (use the unary extension of each true input).
The [ordinary five floor](../erk-five-ring-witness)
requires at least six physical predecessors.
All rows before \(h\) other than the origin are dirty,
because any earlier clean zero would duplicate. Thus
there are at least five distinct dirty clocks before \(h\).

In units \(h=1\), the exact primitive reads of
\(Cd,C^2d\) at \(h\) are zero. On its earlier physical
rows these columns are \(XP_d(c)\) and \(X^2P_d(c)\),
including the origin. Consequently \(P_d=\kappa P\),
\(\kappa\ne0\), with \(P=X^2-6X/5+3/10\) from the two
moments. On each of the earlier dirties, \(A(Cd)\in
d\mathcal P_2(C)\) and the actual degree-three scalar
primitive imply \(Q(c_i)P(c_i)-J(XP)(c_i)=0\) for one
\(Q\in\mathcal P_2\): before \(h\), \(Cd/\kappa=XP(c)\)
on all available predecessors; subtract the actual
primitive defect of \(XP\) from the pure \(A(Cd)\) read.
The resulting polynomial has degree at most four and
cannot vanish identically, since \(P\) is coprime to
\(J(XP)=X^2(X-1)(5X-3)/20\). Five distinct roots are
impossible. This is the terminal-free version of the
[separate literal late-row proof](../erk12-f8-dense-five-four-dirty-rank-two-veto).

## Exactly two dirty labels

Normalize the first dirty label to 1 and call the other
\(s\ne1\). Now \(F_4=\langle d,Cd\rangle\) is separated
by the two labels, \(Ad\) is zero on the first group and
proportional to \(d\) on the other, and the true
\(Ac^2-c^3/3\) coefficient of \(d\) on the first group
is \(2/3\). Row three must be the first on the other
label: a clean or first-label row would have \(Ad=0\)
and its only nonorigin tap zero, making it a duplicate.

**Unequal nonzero \(d\) within one group.**
Then \(F_5=\langle d,Cd,d^2\rangle\), so every clean row
is fully truthful through five. Equal dirty \(d\) at
one label would duplicate through five. A nonzero clean
must occur, or there are at most three distinct clocks.
At the first nonzero clean, the actual \(Ad,A(Cd)\)
reads separately kill each preceding dirty \(d\) group.
An earlier singleton group has zero tap. The clean
needs at least two nonzero site contributions, since
integrating \(X,X^2,X^3\) on just \(0,s_0\) at a nonzero
\(p\) would require \(s_0=2p/3\) and \(s_0^2=p^2/2\).
So both dirty groups must already repeat, and \(s\ne0\).
No zero clean can intervene (duplicate origin).

For the first two dirties of labels \(1,s\), let their
defects be \(-1/2,D_0\), and write the two new defects
at the next repeats as \(a,b\). The physical \(Ac,Ac^2,Ad\)
reads at the first repeat force
\[
 2D_0+s=3s(1-s)\quad\hbox{for }1,s,1,\qquad
 (3-2s)(2D_0+s)=3s(1-s)\quad\hbox{for }1,s,s.
\]
In the second case \(s=3/2\) is thus already impossible.
For a triple at the first repeated label *before*
the other label repeats, the actual \(A(Cd)\) at that
label is affine in the dirty defect, with nonzero
constant \(-D_0/(6s)\) in the first chronology and
\(s^3/12\) in the second. (Use the two original scalar
moments to determine the total taps to each label and
\(A(Cd)=Ad+(s-1)\sum_{c=s}a_j d_j\), or its version
subtracting \(s Ad\) when the lone clock is 1.)
This is incompatible with a homogeneous quadratic in
the defect at three distinct values, as \(F_5\) requires.

Otherwise the first four dirties have chronological
labels \(1,s,1,s\) or \(1,s,s,1\). An original word
\(A(Cd)\) or \(G\) can lie in \(F_5\) only if the divided
differences of its read divided by \(d\), within the
two groups as a function of \(d\), agree. The exact
replay performs this check on the physical first-repeat
and second-repeat solutions, with \(s\ne0,1\) and fresh
\(a,b\ne0\) different from the existing \(d\) of their
group. In the first chronology the \(A(Cd)\) equation
gives \(b=-as(2s-3)/(3s-2)\); \(s=2/3\) already gives
\(D_0=0\), and \(s=3/2\) forces \(b=0\). The \(G\)
residual at that value is \(-(s-1)^2/[2a(2s-3)]\).
In the second chronology the \(A(Cd)\) equation gives
\(b=-a(3s-2)/[s(2s-3)]\), with \(s=2/3\) forcing
\(b=0\). The \(G\) residual is
\(s(s-1)^2(2s-3)/[2a(3s-2)]\). Both contradict.
The triple argument or two-pair argument catches every
order of reaching both repeated labels, regardless of
the rows following the first nonzero clean.

**Constant nonzero \(d\) within each group.**
Before the first clean a repeat would duplicate: its
difference from a same-label original has zero reads
of \(c,c^2,d\) on the original two dirty donors, which
separate them even for \(s=0\). Thus row four is a
clean \(p\ne0\) with taps in the \(d\)-annihilating
line on the two original donors. Its \(c\)-read there
is nonzero and its \(c^2\)-to-\(c\) ratio on the line
is \(2p/3\). Hence \(c,d\) are independent on the old
pair. The column \(A(Cd)-Ad\) is nonzero at \(p\),
so it supplements \(F_4\) to span \(F_5\).
A dirty fifth has zero difference in \(c,c^2,d\)
reads from its earlier same-label copy on the old
pair and \(p\); these are independent because the
clean \(c^2\)-to-\(c\) ratio \(p\) is distinct.
A clean fifth at \(q\) satisfies, with \(y\) the
old pair's linear moment and \(z\) the tap to \(p\),
\[
 y+pz=q^2/2,\quad (2p/3)y+p^2z=q^3/3,\quad
 (p^2/2)y+p^3z=q^4/4 .
\]
For the last relation subtract the common multiple
of \(A(Cd)-Ad\) in the actual cubic primitive defect
on clean rows and calibrate at \(p\). The system forces
\(q^2(q-p)^2=0\), and then the first two equations
give the origin or old \(p\) profile again. This
independent argument also excludes \(s=0\).

## One dirty label

Normalize it to 1. Now \(d,v\) are independent:
otherwise nilpotence gives \(v=0\), making row three
a duplicate. They span \(F_4\), with true
\(Ac^2-c^3/3=(2/3)d+\lambda v\).

**Unequal nonzero \(d\).** If \(v\) vanishes on cleans
and \(d^2\) is independent of \(d,v\), the first
nonzero clean is fully truthful through five yet
sees only \(0,1\), impossible by the two-site test.
Thus \(d^2\in\langle d,v\rangle\). The exact initial
calculation in the [ordered rank-three port proof,
unequal values and zero clean \(v\)](../erk-five-real-rank-three-final#unequal-dirty-values-zero-v-on-every-clean-row)
now applies: row three must be dirty of new defect
\(y\ne0,-1/2\), the fourth is clean at \(3/2\), and
every fifth is a duplicate. This part uses only the
actual row equations and absence of duplicates, not
six-row output weights. The replay below independently
recovers the two fifth tests from the actual first
four.

If \(v\) is nonzero on some clean, \(F_5=\langle
d,d^2,v\rangle\) and clean nonzero \(v\) occurs at one
clock \(p\). The same [exact local proof, nonzero clean
\(v\)](../erk-five-real-rank-three-final#unequal-dirty-values-and-a-nonzero-clean-v-the-remaining-real-branches)
allows \(p\ne0,1\) (if \(p=1\), no first genuine
nonzero outside the two-site grid is possible).
It derives literal first four histories
\((0,1,1,p)\) or \((0,1,p,1)\) and both original
row-five residuals for all new profiles. Those force
the doubled grid \(\{0,a,2a\}\) by row five, with both
dirty and clean nonzero-\(v\) labels on it. No final
weight assumption is used there. At a *first* later
clock outside this grid, the row is clean with \(v=0\),
hence would truly integrate \(X(X-a)(X-2a)\) at its
own nonzero clock; the actual donors make that read
zero. Its primitive \(X^2(X-2a)^2/4\) precludes this.
Thus the whole bank has at most three scalar clocks.

**Equal nonzero \(d=-1/2\).** The third and fourth
rows must be clean, at distinct nonzero \(t,r\):
the original first two nonconstant moments after
subtracting \(\lambda v\) would make any earlier
dirty repeat or old-clock clean a duplicate.
The third row calibrates \(\lambda=4t/3-2\);
the fourth has
\[
 v_3=-t^2/4,\quad v_4=-r^2(3t-2r)/(4t),\quad
 (Av)_4=-r^2(r-t)/4 .
\]
If \(r=3t/2\), the first four conditions force
\(F_5=\langle d,v,Av\rangle,\ Cv=tv\), and
\(G=d/2+(t^2-2)v+(t/2)Av\). At a clean fifth \(x\)
its nonsingular three-read solve gives the tap to
row two as \(x^2(2x-3t)^2/(2t^2)\).
Thus only \(0,t,r\) are possible by \(Cv=tv\),
and each is a duplicate by uniqueness. A dirty
repeat gives the homogeneous solve and duplicates.

Otherwise \(F_5=\langle d,v,Cv\rangle\). The literal
\(Av\) and \(G\) reads calibrate
\[
  Av=\frac{t}{3t-2r}(C-tI)v,\qquad
  G=\frac d2+
       \left[t^2-2+\frac{t(r-t)}{3t-2r}(C-tI)\right]v .
\]
The clean fifth \(x\) has the undivided determinant
proportional to \(x^2(x-t)(x-r)^2\). At \(0,t\) a
genuine nonzero minor guarantees a duplicate even
when a different minor vanishes. At \(r\) only
\(r=2t\) avoids that duplicate. A dirty repeat
with the same \(d\) is a homogeneous system on the
third, fourth and original dirty donors. Its minors
require \(r=1,\ t=1/2\) in the regular chart
(the other root is the already treated \(r=3t/2\)).
In particular both possible fifth rows are at \(r=2t\),
and must have a nonzero actual tap to row four.

The source-rank premise now supplies the last
obstruction. If \(v\) had only the two live clocks
\(t,r\), every first clean outside \(\{0,t,r\}\)
would have \(v=0\), which kills the aggregate taps
to the single dirty label (all dirty \(d\) are equal).
Its earlier clean nodes would lie on the doubled
grid. The genuine cubic hull primitive above forbids
a new such clock. Then there would be at most four
physical clock labels \(\{0,1,t,r\}\), contradicting
dense P4. Therefore there is a third live \(v\) label,
so \(C^2v\) is independent of \(d,v,Cv\) (at row two
the coefficient of \(d\) in a dependence is zero).
Since \(C^2v,A(Cv)\in F_6\), a four-dimensional
\(F_6\) would force \(A(Cv)=p(C)v\) with \(p\in
\mathcal P_2\); any additional \(d\) coefficient is
zero at row two. At the fourth row the only earlier
live \(v\) is at \(t\), so
\(p(r)=t\,t(r-t)/(3t-2r)\).
At the fifth row of the same clock \(r\), the actual
\(A(C-tI)v\) must therefore be zero. It is exactly its
tap to row four times \((r-t)v_4\), which is nonzero.
This closes the last possible two-source case.

## Replay and scope

Run **python3 -B verify.py** and **sha256sum -c MANIFEST.sha256**.
The replay checks the exact chronological scalar systems and
runs the pinned published unequal-\(v\) residuals; their degree
and input identities are justified above. Use RK_RESEARCH_DIR
to locate the canonical research directory if replaying outside
the repository. The proof is mathematical with exact polynomial
replay, not a complete Lean theorem or an exclusion of other
19-stage architectures.
