# When polynomial tests determine the full rooted series

**Quadratics suffice for two invertible stage matrices, and also for
two explicit methods whose first subdiagonals are nowhere zero.**
Here agreement means equality on *all* time-dependent vector fields
of state degree at most two, in all dimensions, or equivalently agreement
on the corresponding elementary weights at **all orders**. For implicit
methods, this refers to the formal or local solution branch, not all
solutions of the stage equations. These are not finite-order criteria.

Work over a field \(K\), with \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\).
For two tableaux use \(A=A_1\oplus A_2\) and the output
\((\mathbf b_1^T,-\mathbf b_2^T)\); for a common matrix just subtract the output rows.
Write \(q=\dim\ker A\). For state degree \(d\ge1\), the following
conditions each suffice to lift restricted agreement to full agreement:

* \(d\ge q+2\);
* \(d\ge q+1\) if \(\mathbf1\notin\operatorname{im}A\);
* \(d\ge q\) for ERK.

All three thresholds are sharp for a common matrix. For ERK one can
also attain the obstruction with two different stage matrices. No
factorial normalization is used.

## One space for the tree test and the step test

Allow arbitrarily many leaf children but at most \(d\) **nonleaf**
children at each vertex. Let \(W\subseteq K^s\) be the span of their
Butcher vectors. It is the least subspace containing \(\mathbf1\)
stable under \(C\) and the symmetric multilinear operations
\[
 \mu_k(\mathbf v_1,\ldots,\mathbf v_k)\coloneqq(A\mathbf v_1)\odot\cdots\odot(A\mathbf v_k),
 \qquad 1\le k\le d.
\]
Indeed \(C\) adds one leaf at the root, while \(\mu_k\) puts the given
trees under a new root. Decomposing the root into its leaf and nonleaf
children gives the converse. A basis is obtained by retaining independent
columns, testing each operation only on basis tuples. With \(r=\dim W\),
a sufficient order cutoff is \(N_{r-1}\), where \(N_0=1\) and
\(N_{j+1}=1+\max(1,d)N_j\): each nonstationary round gains dimension.
This elementary cutoff, with \(r\le s\), need not be sharp. At \(d=0\)
only \(C\) remains; the test just compares total weights at each clock.

For ERK these raw tests are equivalent to equality of actual steps for
every state dimension, every polynomial in the state of degree at most
\(d\), and arbitrary time dependence. For sufficiency iterate the
stage-slope equations starting at zero. Each coefficient, sampled at
\(t+h c_i\), is a polynomial in \(c_i\) by interpolation on the distinct
clocks, also over finite fields. Expanding the state polynomial shows
each new slope component belongs to \(W\). Strict triangularity makes
the iteration exact after at most \(s\) rounds. Conversely, for any
allowed tree use a triangular system with one coordinate per vertex,
\[
 y_v'=t^{\ell_v}\prod_{w}y_w ,
\]
where \(\ell_v\) counts the leaf children and the product ranges over
nonleaf children. Start at \(t=0,y=0\) with \(h=1\). From leaves up,
the stage slopes are exactly the subtree vectors, so the root coordinate
reads the raw weight. This probe has unique stages even for implicit
methods. For general implicit systems the sufficient direction holds
for the formal branch with formal time coefficients (iterate modulo
successive powers of \(h\)), or the local real branch for smooth data
by Picard convergence for small steps. The probe reads the weight
times \(h^{|T|}\) at general \(h\). No assertion about unrelated
implicit solution branches is needed.

## The rank obstruction

For \(d\ge1\) put
\[
 U\coloneqq K[C](K\mathbf1+AW),\qquad
 U^j=\operatorname{span}\{u_1\odot\cdots\odot u_j:u_i\in U\}.
\]
The root decomposition gives \(W=U^d\): clock polynomials multiply
together and the unit pads shorter products. If \(U^j=U^{j+1}\) for
any \(1\le j\le d\), all later powers coincide. Then \(W\) is a
unital coordinatewise algebra stable under \(A\), hence contains every
rooted vector, by extension and rooted sum. Thus failure to span the full
rooted algebra forces
\[
 d-1\le\dim W-\dim U
 \le\dim\ker(A|_W)-\mathbf1_{\mathbf1\notin AW}.
\]
This proves the first two criteria, with the stronger test using \(AW\)
rather than \(\operatorname{im}A\).

For ERK choose the shortest chronological prefix where \(W\) is not
an algebra. Restriction to a prefix gives exactly its own reachable
space by triangularity. The last coordinate axis is not in that space:
otherwise it would be the product of the previous algebra with \(K\).
But this axis belongs to the prefix kernel, and the first row is zero.
Thus the right side above is at most the prefix nullity minus two.
Prefix nullity never exceeds final nullity, since each new stage adds
at most one to the rank. Failure therefore requires \(q\ge d+1\).

There is also a clock obstruction. At a fixed clock the coordinates of
\(W\) are samples of polynomials of degree at most \(d\) on the points
\(A_i|_W\), where \(A_i\) denotes row \(i\). With at most \(d+1\)
distinct such points, products of separating affine factors give every
point indicator. Clock masks in \(K[C]\) then isolate the indicators
globally. Thus failure requires at least \(d+2\) distinct profiles at
one clock, and another clock since a single clock gives only constants.
In particular \(s\ge d+3\).

## Sharpness in the minimum width

Over \(\mathbb Q\) take a donor \(o\), followed by stages
\(i=0,\ldots,d+1\). Let \(e_j^T\) read a coordinate and let \(L\) be
the \((d+1)\)-st forward difference on the numbered stages.
Use one of the following:

1. ERK: \(A_o=0,\quad A_i=e_o^T+i(e_0^T-e_o^T)\).
2. DIRK: as in 1, adding \(L\) to the last row only.
3. DIRK: \(A_o=2e_o^T,\quad
 A_i=e_0^T+i(e_o^T-2e_0^T+e_1^T)+[i=d+1]L\).

Their ranks are \(2,3,4\), respectively, by inspection of the row
spans; the nullities are \(d+1,d,d-1\). The donor clock is \(0,0,2\),
respectively, while all numbered clocks are one. On those rows \(A\mathbf c\)
is \(i,i,1+i\), respectively. Hence \(W\) contains all live polynomials
of degree at most \(d\) and the independent donor coordinate. Conversely
this space is closed: \(L\) kills it and \(A\) returns affine samples
on numbered stages. In case 3, \(AW\) has dimension three and contains
the unit since \(W\) permits independent values at \(o,0,1\).
In every case \(L\) kills \(W\), but
\(L(A\mathbf c)^{\odot(d+1)}=(d+1)!\). Perturbing uniform output weights by a
sufficiently small positive multiple of \(L\) keeps both outputs strictly
positive and consistent.

For two distinct ERKs, split the nonzero numbered indices of case 1
by the sign of their coefficient in \(L\), retaining \(o,0\) in both.
Split \(L\) into its positive and negative parts, give each output the
same extra positive masses at \(o,0\), then divide by the common total.
Each matrix still has rank two, and the combined nullity is \(d+1\).

## A physical quotient need not minimize the output

Select coordinate functionals on \(W\) greedily in stage order, retaining
each independent one. Let \(P\) select these \(r\) coordinates, and let
\(M\) invert \(P|_W\). An actual \(r\)-stage tableau is
\[
 A'\coloneqq PAM,\quad (\mathbf b')^T\coloneqq\mathbf b^TM,\quad\mathbf c'\coloneqq P\mathbf c.
\]
Inductively its allowed tree vectors are the selected coordinates of
the originals, since \(MP\) fixes \(W\) and \(P\) preserves products.
Moreover \(M\mathbf1=\mathbf1\) and \(CM=M\operatorname{diag}(P\mathbf c)\),
so reconstruction is affine within clocks. Each old row reconstructs
from pivots no later than itself. Thus strict or weak lower triangularity
and all retained diagonal entries survive, including a common diagonal.
No lower dimension permits linear recovery of *all* original stage
profiles. Signs of coefficients need not survive.

In the [seven-stage quadratic example](POLYNOMIAL-BLIND-SPOT.md) put
\(\mathbf x=A\mathbf c^{\odot3}/6\). It equals the second-level index there and vanishes
elsewhere. The space \(W\) has basis
\(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf x,\mathbf x^{\odot2}\):
these columns are reachable and their span is closed. It separates all
seven stages but has dimension six. The last slope reconstructs as
\(z_o-3z_{2,1}+3z_{2,2}\), not by merging duplicates.

Yet the output minimum over \(\mathbb Q\) or \(\mathbb R\) is **five**.
Keep the donor and three first-level rows; use just one terminal row
\((7/3)\Delta_1\). Give each first-level row weight \(1/7\), the donor
\(10/49\), and the terminal row \(18/49\). The zero-clock moments of
degrees \(0,1,2\) in the terminal index are unchanged:
\((4/7,6/7,14/7)\). This suffices since each allowed tree samples a
quadratic or lower on that line. Conversely these moments are
\(\mathbf b^T P_0 \mathbf x^{\odot j}\), with \(P_0\) the polynomial clock-zero mask
on the union of clocks of the two tableaux. They are forced by the
restricted weights. The two-by-two moment determinant is \(20/49\),
so at least two zero-clock rows are necessary even without triangularity.
Each of clocks \(1,2,3\) has nonzero total weight and needs its own row.

The [exact replay](check_polynomial_quotient.py) checks the rank
examples and the five-stage comparison by saturation over rationals.
These are written arguments, not Lean certificates.

## Unit subdiagonals: sharp linear horizon, even over rings

Let \(R\) be any commutative unital ring. Use the \(R\)-span in the
definition of \(W\). The invertible-matrix result still holds:
Cayley–Hamilton makes the inverse a polynomial in the matrix, so
\(AW=W\) and \(\mu_2\) gives all products.

For two ERKs \(A,B\) of widths \(m\ge n\ge1\) with unit first
subdiagonals, agreement of quadratic-allowed weights through order
\[
 H=\max(m,2n-1)
\]
is equivalent to agreement of **all** rooted weights. This cutoff is
sharp over the rationals, even if *all* tree shapes below it are tested.
There is also an entrywise criterion. Let \(P:R^m\to R^n\) truncate
and let \(I_i\) be the ideal generated by entries of \(BP-PA\) in rows
up to and including \(i\). The criterion is
\[
 b_A^T=b_B^T P,\qquad b_{B,i}I_i=0\quad(1\le i\le n).
\]
Over a field, if both final weights are nonzero the tableaux must be
identical.

**First reduce to equal widths.** Tall trees of orders \(m,m-1,\ldots,n+1\)
force the extra left output weights to vanish, one at a time. Indeed the
first \(k-1\) entries of \(A^{k-1}\mathbf1\) vanish and the next is a
unit. Truncation to \(n\) preserves all remaining profiles. Henceforth
take \(m=n\) and \(P=I\).

**Generate the whole joint algebra at order at most \(2n-1\).** Put
\[
 K_A=[\mathbf1,A\mathbf1,\ldots,A^{n-1}\mathbf1],\quad
 T=K_B K_A^{-1},\quad D=A\oplus B,\quad g(x)=(x,Tx).
\]
Both Krylov matrices and \(T\) are lower triangular with units on the
diagonal; \(T\mathbf1=\mathbf1\) and \(TA=BT\) by shifting columns.
Every graph vector \(g(x)\) is a combination of joint tall profiles
through order \(n\). The ideal \(I_i\) is equivalently generated by the
entries \(T_{kj}\) with \(j<k\le i\): modulo \(I_i\) the leading
prefixes coincide, so the Krylov prefixes agree and the prefix of
\(T\) is the identity. Conversely vanishing of those entries makes
the prefix the identity by row sums, so \(TA=BT\) gives equality
of the prefixes.

We claim all \((0,T_{ij}e_l)\) for \(j<i\le l\le n\) lie in the span
of allowed vectors through order \(2n-1\). Descend in \(i\). Use
\[
 D^r\bigl(g(e_j)\odot g(A^{i-1}\mathbf1)\bigr)
 =\Bigl(0,\sum_{k=i}^n T_{kj}(B^{i-1}\mathbf1)_k B^r e_k\Bigr),
 \qquad 0\le r\le n-i.
\]
The product joins the roots of two tall trees, so has at most two
children; the unary extensions preserve admissibility. The order is
at most \(n+i-1+r\le2n-1\). Terms with \(k>i\) are already in the
span by descent and triangularity. The remaining scalar
\((B^{i-1}\mathbf1)_i\) is a unit, and the vectors \(B^r e_i\) form a
triangular basis of the suffix with units on the diagonal. This proves
the claim.

Hence that span contains every \((0,z)\) with \(z_i\in I_i\). Since
\(((T-I)x)_i\in I_i\), adding the graph gives every \((x,x+z)\).
Conversely the latter space is a unital algebra stable under \(D\) by
the nested ideals and the definition of \(I_i\); thus it contains
every joint rooted vector. Testing the output on this space proves
both the cutoff and the criterion.

The construction only uses tall trees and extensions of a root with two
tall branches. More precisely, join two tall trees of orders \(i,a\)
at their roots, where \(2\le i\le a\le n\), then extend at most \(n-i\)
times. Together with the tall trees through order \(m\), these
\((n-1)n(2n-1)/6\) further profiles suffice.

**Sharpness.** For \(n\ge2\), let \(A\) shift by one, with first
subdiagonal all ones and other entries zero. Let \(B\) agree except
for its last row \(\theta A_{n-1}+(1-\theta)A_n\), where
\(0<\theta<1\). Choose uniform \(b_B\) and move a fraction \(\theta\)
of its last weight to the preceding weight to obtain \(b_A\). Both
outputs are strictly positive. The last row of \(B\) multiplies
weighted averages of branch factors, while the comparison output
takes the weighted average of the products. They agree if at most
one branch factor differs. For the shift, row \(i\) returns one on
trees of edge height below \(i\), zero otherwise. A differing branch
factor therefore costs at least \(n-1\) vertices. Two tall branches of
that size attain the first difference \(b_{B,n}\theta(1-\theta)\)
at order \(2n-1\). For \(n\ge3\) both differing branches are nonleaf,
so the same pair agrees on every time-dependent affine test at all orders.
Extra inactive shift rows may pad the larger width.
For the other bound, when \(m\ge2\) take shifts of widths \(m,n\) with
outputs \(e_1+e_m-e_{m-1}\) and \(e_1\), respectively. They first differ
on the order-\(m\) tall tree. For \(m=n=1\) different output sums suffice.

The ring statements concern raw elementary weights. Polynomial time
coefficients still give the step implication, but arbitrary functions
of time need not respect congruences over a general ring.

The [literal-tree replay](check_unit_horizon.py) checks both sharpness
families over the rationals and verifies the predicted quadratic module
size and output annihilators for widths six and five over \(\mathbb Z/12\).
