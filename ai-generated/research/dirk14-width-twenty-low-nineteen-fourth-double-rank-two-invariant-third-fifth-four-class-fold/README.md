# The invariant-third rank-two DIRK14 core is a triple or two actual grade-ten pairs

**Exact scope.** Consider real ordinary order fourteen
at width twenty, with original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(f_5=4\), and maximal clock-invariant
\(U\subset M_4\) of dimension two. Grade is rooted
size minus one; \(M_j=\operatorname{Ann}E_{13-j}\),
\(K=M_3\), \(M_2=\mathbb Rq\), and \(C\) the original
diagonal clock. In the \(K=U\) branch, the actual
supported classes consist of one same-clock triple or
two same-clock pairs (their class labels may coincide).
Every class has actual row-profile equality through
grade ten. The original widths in certain causal and
ordinary-weight-guarded class folds are then impossible.
No general \(K=U\) or \(U=2\) exclusion is asserted.

## 1. Original split and the exact local trace

Always \(q\in U\) in dimension two. Otherwise \(q,Cq\)
are independent modulo \(U\), since a first dependence
would put \(q\) in an invariant subspace inside \(M_4\).
They fill \(M_4\) together with \(U\), but \(C^2q\in M_4\)
by the true clock advance, making all of \(M_4\)
invariant. If \(K\ne U\), then \(U\cap K=\mathbb Rq\)
implies \(Cq\in\mathbb Rq\); with \(k\in K\setminus U\)
one has \(M_4=U+\operatorname{span}(k,Ck)\) by the same
first-dependence argument. That branch is not folded below.

At the exact present ranks, full \(E_{12}\) pays the
original \(D_1=0\), and the shared original forward
flags give \(C(2), f_6=5,f_7=6\), as in
[the exterior ingress before visible cubic](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#2-shared-forward-flags-and-the-genuine-exterior-axes).
We give the relevant noninvariance tests explicitly so
that no rank-one or signed-pool hypothesis is imported.

For any assumed clock-invariant space \(V\) use the
causal clock quotient: reduce a basis within each actual
numerical clock with first nonzero pivots, subtract its
pivot multiples and keep the other coordinates, and
let \(E\) reinsert zero pivots. Its projection \(\pi\)
commutes with the clock and \(\pi A E\) is triangular
in forward order, or \(\pi N E\) in reflected order
with reflected clock \(Y=I-C\) and reflected transpose
\(N\). This follows because the subtractions affect
their own clock only at and after each pivot. For a
forward pure \(V\) the retained scalar weight is
\(b^{\mathsf T}E\) times the retained unit profile
\(\pi\mathbf1\); the original scalar moments persist
since \(b\) kills \(V\). For a reflected \(V\subset M_j\),
the retained ordinary reflected weight is \(\pi w\),
where \(w\) is the original reflected ordinary weight.
Here the moments persist because every omitted vector,
including its clock powers, has coordinate sum zero.
These are original moment tests, not full order
assertions for either quotient.

If \(F_j\), \(j=5\) or \(6\), were invariant, the true
primitive discrepancy for scalar inputs of degree four
would be killed, and the omitted advance would project
from \(A F_j\subset F_{j+1}\) with rank at most one.
In reflected orientation the same rank bound applies to
invariant \(M_5\): the degree-four reflected primitive
error is in \(M_5\) by original Fubini against \(E_8\),
and the omitted advance lies in \(M_6\). If \(M_6\)
were invariant, the degree-six reflected primitive
error is in \(M_7\) by the original \(6+7=13\)
pairing and the omitted advance also lies in \(M_7\);
the projected rank is at most \(8-6=2\).
In each test use the first two nonzero live retained
clock labels \(a,b\), or the first three \(a,b,d\)
in the last test. They exist by applying the true
scalar quadrature to the square of the hull of zero
and all live nonzero labels if fewer exist. Take input
polynomials \(X(X-a)(X-b)\mathcal P_1\), or
\(X(X-a)(X-b)(X-d)\mathcal P_2\), respectively.
The retained input vanishes through the witness raws
by physical chronology. The required primitive values
there have rank two or three: simultaneous zeros
would give double roots at zero and at all the witness
labels, impossible in primitive degree at most five or
seven unless the input is zero. Each contradicts the
preceding projected rank bound.

Consequently \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\) by their
unit rank gains, and the scalar powers give corresponding
equalities for \(E_6,E_7\). Also \(M_5,M_6\) have no
new clock-local eigenvector beyond \(U\). At either
codimension-one step such a vector outside the previous
space, together with that space, would span a
clock-invariant entire next space, by the true advance.

Now take \(K=U\). At each numerical clock let \(I\)
be the actual support of the part \(U_I\) of \(U\) at
that clock. A local trace annihilator on \(I\), extended
by zero, is a clock eigenvector. The preceding
maximality and no-new-eigenvector facts therefore give
\[
    E_5|_I=E_6|_I=E_7|_I=E_9|_I=E_{10}|_I=U_I^\perp .
\]
For the last equality use \(M_3=U\) itself; for the
first two use the clock-step equalities at a single
actual clock. The true degree \(5+5=10\) product
shows this common trace is a unital coordinatewise
algebra over the reals. To identify it, partition
the actual coordinates by equality on all its
vectors. A generic linear combination of its vectors
separates the classes; polynomial interpolation in
that vector yields all class indicators. Thus the
algebra is exactly the class constants, and \(U_I\)
is the direct class-wise zero-sum covector space.
There are no singleton classes on the actual support
of \(U_I\). On a rank-one support, the same conclusion
can also be seen from signed inertia: the nondegenerate
diagonal with entries \(u_i\) has both signs because
the constant vector is isotropic; its isotropic
subspace \(E_5|_I\) of dimension \(|I|-1\) by
the exact trace can have dimension at most the
minimum of the two inertias, hence \(|I|=2\).
The total class codimension is two, proving precisely
one triple or two pairs, with the asserted **grade-ten**
equality, not weak clock coincidence.

## 2. Causal class averaging preserves order fourteen

Choose one or more of these nontrivial classes for
merger, retaining all other actual rows separately.
For a merged class \(I\) with ordinary pool
\(B_I=\sum_{i\in I}b_i\ne0\), let the corresponding
row of \(\pi\) average with coefficients \(b_i/B_I\).
If every \(b_i\) there is literally zero, any average
with sum one is allowed. A zero pool with nonzero
individual weights is **not** covered by this rule.
Let \(E\) duplicate representative values within
each merged class, \(D=I-E\pi\),
\(\widetilde A=\pi A E\), and
\(\widetilde b^{\mathsf T}=b^{\mathsf T}E\).
Then \(\pi E=I\), \(b^{\mathsf T}D=0\),
\(\widetilde b^{\mathsf T}\pi=b^{\mathsf T}\),
and all these maps commute with their clocks;
in particular \(\widetilde A\mathbf1=\pi c\).
Assume the actual \(\widetilde A\) in the chosen
representative ordering is lower triangular, and
\[
                          D_2^{\mathsf T}D E_{11}=0 .
\tag{1}
\]
Here the original forward-coordinate adjoints are
\[
 D_1=A^{\mathsf T}b-(1-c)\odot b=0,\qquad
 D_2=A^{\mathsf T}((1-c)\odot b)
                    -(1-c)^{\odot2}\odot b/2\in\mathbb R q .
\]
Their grade membership is from the
[original terminal rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#1-what-the-original-last-row-operation-does-and-does-not-buy);
the zero of \(D_1\) is original because \(E_{12}\)
is full. Condition (1) holds if all classes on
which \(q\) is nonzero are merged, since
\(q^{\mathsf T}E=0\) and \(q\) kills \(E_{11}\).
It also holds if no \(q\)-carrying class is merged,
or if \(D_2=0\). No independent class component
of \(q\) is asserted to kill \(E_{11}\).

Here is the actual graded comparison. Write \(\Phi\)
for original rooted stage fields and \(\widetilde\Phi\)
for the smaller tableau. Original advanced child
fields \(A\Phi\) are class-constant through grade
ten. At total grade at most thirteen a product
cannot contain two advanced factors departing
from their class constants (each such factor
has grade at least eleven). If one departs, the
others are class-constant, so its pure projection
difference is still killed by \(\pi\). Hence projection
commutes with these original products through
grade thirteen. In a child advance the exact
projected recursion is
\(\pi A\Phi=\widetilde A\,\pi\Phi+\pi A D\Phi\).
As \(D E_{10}=0\), the comparison difference
\(\pi\Phi-\widetilde\Phi\) starts at grade twelve.
In that grade it is zero except for a unary
advance with child grade eleven, where it is
\(+\pi A D\Phi_{11}\).
At grade thirteen the only possible differences
are the direct unary \(+\pi A D\Phi_{12}\),
the unary propagation \(+\widetilde A\pi A D\Phi_{11}\),
and the multiplication \(+C'\pi A D\Phi_{11}\)
by a leaf advance (\(C'=\operatorname{diag}(\pi c)\)).
There is no second high-grade product difference,
since the grade sums would exceed thirteen.

After applying the actual smaller weight, the grade
twelve error and direct grade-thirteen unary error
are killed by \(b^{\mathsf T}A D=0\) from \(D_1\),
clock commutation and \(b^{\mathsf T}D=0\).
The propagated unary term uses
\(b^{\mathsf T}A E\pi A D=b^{\mathsf T}A^2D\)
because the subtracted \(b^{\mathsf T}A D A D\)
is zero. The original adjoints give the signed
identities
\[
           b^{\mathsf T}A^2D=+D_2^{\mathsf T}D,
                       \qquad b^{\mathsf T}CA D=-D_2^{\mathsf T}D .
\]
For the first use \(b^{\mathsf T}A=b^{\mathsf T}(I-C)\);
the scalar term \(b^{\mathsf T}(I-C)^2D/2\) vanishes.
The second follows by subtracting the first from
\(b^{\mathsf T}AD=0\). Both remaining grade-thirteen
errors therefore vanish by (1). This proves all
rooted weights through order fourteen, not all
orders. The resulting smaller ordinary DIRK
contradicts the
[original real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md)
(pad by isolated zero-weight rows if necessary).

For an explicit causal example, disjoint contiguous
merged class blocks yield a lower triangular
\(\widetilde A\); outside these blocks the physical
order is not changed. Another actual one-sided case
is a pair \(\{e,\ell\}\), \(e<\ell\), on which \(q\)
is supported, choosing its earlier physical
position. Since \(q\) is a nonzero multiple of
\(e_\ell-e_e\), for every strictly interposed
raw \(k\) outside the other class,
\[
            0=(A^{\mathsf T}q)_k
                         =q_\ell A_{\ell k}
\]
by \(A^{\mathsf T}q\in M_3=U\) and \(A_{e k}=0\).
Thus if no member of the other class lies in
that interval, all later-member taps capable of
making an upper entry vanish. The earlier
representative is causal: columns shifted from
\(\ell\) to \(e\) cannot create an earlier upper
entry, and averaging the two rows creates no
tap to any later retained row. The same conclusion
holds if the actual interposed taps into \(\ell\)
are verified zero individually. No assertion
regarding a crossing member of the other class
follows from \(A^{\mathsf T}q\in U\) alone.

Noncausal interpositions or a nontrivial zero
ordinary pool are not excluded by this average
fold. No computation, new global stage bound,
or claim for the separate \(K\ne U\) case is made.
