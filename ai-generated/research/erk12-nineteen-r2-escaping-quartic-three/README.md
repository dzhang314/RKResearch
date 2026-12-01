# A rank-three ERK12 quartic room cannot escape the two-head invariant core

**Result.** In the real strict width-nineteen ordinary
order-twelve \((f_5,f_6)=(5,6)\) forward flag with
\(r=2\), actual \(f_4=3\) implies \(F_4=U\).
In particular no rank-three *escaping* quartic head
survives. This fact uses no assumption on first-residual
labels, ordinary weight placement, or stationarity.
For the three-label nonzero-living-head case, the
[separate invariant-quartic exit](../erk12-nineteen-minimal-sixth-three-label-r2-invariant-quartic-complete/README.md)
then excludes \(f_4=3\) entirely. No unrestricted
stage endpoint changes; real **19–21** remains.

Use true grade equal to rooted size minus one,
\(c=A\mathbf1,\ C=\operatorname{diag}(c_i)\), and original
\(A,b,E_j,F_j\). Write \(P_j=\mathbb R[X]_{\le j}\).
The
[actual minimal-sixth ingress](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker)
gives
\[
       F_5=U+wP_1(C),\qquad F_6=U+wP_2(C),\qquad
       CU\subset U,\qquad \dim U=3 .
\]
There are at least four distinct effective head labels
modulo \(U\) by noninvariance of true \(F_6\).
The actual \(F_3\) rank is two by nonzero quadratic
defect and strict pure growth to \(f_4=3\).

First the genuine one clock mark \(CF_4\subset F_5\)
shows \(F_4\subset U+\mathbb Rw\): a true \(F_4\)
head coefficient is initially affine in \(F_5\);
its \(C\)-mark is also affine, hence its original
polynomial coefficient has degree zero.
The polynomial comparison has degree at most two
on at least four effective labels.
For \(F_3\), both
\(CF_3\subset F_4\) and \(C^2F_3\subset F_5\)
are actual paid clock marks, at grades four and five.
The same comparison then excludes even a nonzero
constant head, whose second shift has degree two.
Thus \(F_3\subset U\).

If \(F_4\ne U\), the common dimension-three
spaces have \(F_4\cap U=F_3\):
the nonzero head is exactly one new direction.
Consequently the **actual**
\(CF_3\subset F_4\cap U=F_3\);
so \(F_3\) is invariant under the physical clock.
This is impossible with \(f_4-f_3=1\) by the
true outgoing grade-three Hermite gain.

For precision the latter is the \(r_{\rm H}=2\)
specialization of
[RKCert.Endpoint.outgoing_nodal_gain](../../lean/RKCert/NodalHermiteRank.lean).
Use base column \(\mathbf1\), original strict
\(N=A\), source \(F_3\) and target \(F_4\).
Invariance gives all *actual* spectral masks
on \(F_3\). We have \(F_3\subset F_4\) and
\(AF_3\subset F_4\) by original grades, and for
each polynomial of degree at most three,
the genuine primitive defect \(A P(c)-(JP)(c)\)
is through \(F_4\). There are at least two
distinct nonzero numerical fibres whose full
constant read cannot be matched by \(F_3\).
Indeed at a nonzero ordinary pooled score
such matching would put the localized literal
indicator into \(F_3\), contradicting its true
ordinary-zero moment. At least two such
nonzero scored labels exist by the exact
positive moment \(X(X-a)^2\) if there were
only one possible nonzero scored label \(a\),
or by \(X\) if there were none. This is not
a sign assumption on individual weights.

Equivalently a short original proof of this
application is as follows. Take the first two
different nonzero clock failures \(a,b\) to
match a fibre's constant as its physical
prefix is revealed. The existence is just
proved. Pick \(H=X(X-a)\).
On the strict predecessors of the second
failure the actual \(H(c)\) can be cleared
by a correction \(u\in F_3\):
\(H\) vanishes at \(0,a\), and all other
already measured fibre constants are
locally matchable. Combine the individual
corrections by the genuine invariant masks.
For any \(q\in P_1\), the actual input
\(H(c)q(c)+u q(c)\) is true through grade
three and zero on that whole strict prefix.
Its numerical \(A\)-advance is therefore
zero through the second failure. Its
actual defect after subtracting scalar
\(J(Hq)(c)\) lies in \(F_4\). If this
defect lies in \(F_3\), its prefix read
would match the scalar primitive at both
failed fibres. Thus that primitive is
zero at \(a,b\). It is also zero at
origin, with derivative zero at \(0,a\).
These are five roots with multiplicity
for degree at most four, so
\(J(Hq)=0\), hence \(q=0\).
The two true directions indexed by
\(P_1\) are therefore independent in
\(F_4/F_3\), contradicting its dimension
one. This proves the claimed absence
of escaping \(f_4=3\).

[EscapingQuarticThree.lean](EscapingQuarticThree.lean)
checks the grade and root-multiplicity budget on the
four stock releases. The cited causal nodal theorem
is already native; the specific real stage
identifications here are written.
