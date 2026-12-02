# Chronological class contraction through two additional rooted grades

This is an exact finite-order transfer for real RK tableaux, not a
general converse from stage-equivalence or a full-series minimality
claim. Applied to the DIRK14 M₄ residual, it excludes certain
literal-class repetitions whose ordinary weight already lives at
the earliest representative. Later signed weights are out of scope.

## 1. Statement

Let \(A,b,c=A\mathbf 1\) be a real lower triangular RK tableau.
Suppose a partition of the physical rows has constant numerical
clock on each class, and that every true rooted stage vector
through rooted grade \(m\) (tree size minus one) is constant on
each class. Here \(m\ge2\).
Assume every non-earliest physical member of a class has weight
zero, and the two literal reflected conditions hold:
\[
 b^\top A=b^\top(1-C),\qquad
 b^\top(1-C)A=\tfrac12 b^\top(1-C)^2,\qquad C=\operatorname{diag}(c).
\]
Order the classes by their earliest physical members. Let \(\pi\)
read the earliest member of each class, \(E\) prolong class
values to all physical rows, and \(P=E\pi\). Then the
class tableau \(A'=\pi A E,\ b'^\top=b^\top E\) is lower
triangular and has the same rooted elementary weights as the
original through grade \(m+3\), i.e. through tree order \(m+4\).

In particular if the original has order at least \(m+4\), so
does this smaller tableau. The earliest representative preserves
each retained actual diagonal: no earlier physical row is in
the same class to alter its diagonal class sum. A zero diagonal
or a common diagonal is therefore retained if imposed originally.
There is no assumption that \(A\) preserves the entire
class-constant subspace.

## 2. Error expansion with actual short contexts

The projector \(P\) is an algebra endomorphism of the stage
coordinate algebra (classes are duplicated), fixes the unit,
and commutes with \(C\) by clock-locality. Surplus covectors are
not declared zero; instead \(b^\top(I-P)=0\) follows specifically
from the assumption about individual ordinary weights.
A numeric row supported on earliest representatives is fixed
by right multiplication by \(P\). In particular every row
\(b^\top f(C)\) is fixed by \(P\) and kills \(I-P\).

Let \(\Phi(t)\) be the true stage vector, recursively
\[
  \Phi([t_1,\ldots,t_\ell])
    =\bigodot_j A\Phi(t_j),\qquad \Phi(\bullet)=\mathbf1.
\]
Let \(\widetilde\Phi(t)=E\Phi_{A'}(t)\). It satisfies the same
recursion with a \(P\) after each product:
\[
 \widetilde\Phi([t_1,\ldots,t_\ell])
        =P\!\left(\bigodot_j A\widetilde\Phi(t_j)\right).
\]
For grades through \(m\), \(\widetilde\Phi=\Phi\) by induction,
because every such true stage is already fixed by \(P\).
A first change at a subtree therefore has grade at least \(m+1\).
Within any grade-\((m+3)\) tree there cannot be two changed
children at the same vertex: their two branch contributions
would have total grade at least \(2(m+2)>m+3\).

More explicitly at a node with at most one changed child, the
difference between its projected and true vectors is
\[
 (P-I)\Phi(t)+P M_f A
          \big(\widetilde\Phi(t_j)-\Phi(t_j)\big),
\]
where \(M_f\) multiplies coordinatewise by the product of the
outputs \(A\Phi\) of the unchanged side branches. If no child
changes the second summand is zero. Iterating on the unique
possible high branch expresses the weighted error as a sum of
literal \((P-I)\) insertions in contexts of at most two further
vertices; each extra side leaf contributes one such vertex.
Because \(b^\top P=b^\top\), it suffices to list the actual
possible coefficient rows on an inserted \((P-I)\):
\[
  b^\top,\qquad b^\top A,\qquad b^\top A P A,\qquad b^\top C A .
\]
One parent with a side leaf gives \(C A\) since \(A\mathbf1=c\);
two consecutive unary parents give \(A P A\). No other context
fits in two vertices. The first reflected equation makes
\(b^\top A=b^\top(1-C)\), so \(b^\top A P=b^\top A\)
and \(b^\top APA=b^\top A^2=b^\top(1-C)^2/2\).
Also
\[
 b^\top C A=b^\top A-b^\top(1-C)A
          =b^\top\big((1-C)-(1-C)^2/2\big).
\]
Every listed row is therefore \(b^\top f(C)\) and annihilates
\(P-I\). All weighted errors vanish through the promised grade.
Since \(b'^\top\Phi_{A'}=b^\top\widetilde\Phi\), this proves the
claim for the actual contracted tableau.

## 3. Scoped DIRK14 implications

Within the real width-19 terminal-one C(2), full-E₁₁ M₄ chart,
\(D_\infty=\operatorname{Ann}U\) has dimension \(19-k\),
contains \(E_9\), and the two literal reflected equations above
are genuine on the actual tableau. If \(D_\infty\) is a real
literal class space, the partition in the theorem is precisely
its physical classes. For example, this holds in the one-core
no-active-pole shape where every clock has only a clean state,
a fixed nonzero head state, and the one separate mask if present.
We do not infer it for an arbitrary local extra block merely
from its dimension.

* For \(k=2\), if every removed copy had \(b=0\), contraction
  with \(m=9\) would produce a **17-stage real DIRK of order
  at least thirteen**, contradicting the
  [verified real lower bound](../dirk13-real-eighteen-lower/README.md).
* For \(k=1\) with the actual nonzero cubic reverse mark
  \(d\in U\), \(E_{10}=\operatorname{Ann}d=D_\infty\).
  The same argument with \(m=10\) gives an **18-stage real
  DIRK of order at least fourteen**, contradicting the
  [paid order-fourteen floor](../../lower-bounds/paid-beta/DIRK-PAID-ORDER-FOURTEEN.md).

Thus in these exact literal-class pockets there must be at least
one actual **later physical copy** with nonzero ordinary weight.
This does not assume a sign for that later weight and does not
exclude the genuinely signed configurations themselves.
