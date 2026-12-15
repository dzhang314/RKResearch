# A genuine nonsparse three-port SDIRK6 fixture

**Result.** The ordinary second- and fifth-order conditions do
not imply the zero mean \(M\mathbf g=0\), or a vanishing
weighted square of the reverse defect, even within the real
decoder-free fixed-head sixteen-stage three-port architecture.
The narrower grouped reverse law already assumes a zero mean and
is not part of this example. The fixture below
has scalar precision nine and **exact ordinary order six**.
It does not pass order seven, is not a nominal order-ten
tableau, and does not change any stage bound.

## Construction

Keep the sealed seven-row head and its genuine
size-four return \(D_7\) from the three-port archive. Let \(G\)
be its physical common diagonal. As in the existing
scalar-precision fixture, take the live unit reverse labels
\[
 1,\quad a=2-\sqrt2,\quad 2,\quad 0,\quad b=2+\sqrt2,\quad T .
\]
If \(B_5\) is the hull of the first five labels, define
\begin{equation}
 T\coloneqq \mathcal M(XB_5)/\mathcal M(B_5).
 \tag{1}
\end{equation}
Here \(\mathcal M(f)=\int_0^1 P(Y) f(Y/G)\,dY\), with \(P\)
the hull of the three protected physical reflected clocks.
Thus the physical nine-site hull has integral zero, and
the ordinary cardinal quadrature is exact through degree
nine. The replay encloses nonzero cardinal masses and
separates all nine physical clocks and the divisor in (1).

Choose the **old** reverse rows at \(1,a,2\), in that order.
Put one fresh row at every live label; split the three
repeated site masses equally, retaining the full masses at
the six other sites. In the twelve physical virtual reverse
rows, all diagonals are one; every later row at label \(x_i\)
has only the possible strict tap \(x_i-1\) to the first old
row. Its row sum is \(x_i\), and the protected columns are
isolated. Thus the weighted transpose is well-defined and is
lower triangular in forward order. If \(B\) is this forward
suffix primitive, the forward head-to-suffix feed is the
archived \((EJ-BE)D_7\), evaluated at the forward coordinates
\(1/G-x_i\). Keep the seven head weights zero before
contraction. The protected forward suffix rows have only the
self diagonal in \(B\); the same literal evaluation and
strict-feed rows of \(D_7\) therefore give the three exact
diagonal-twin redirects. The contracted physical stage count
is \(7+12-3=16\), with common nonzero diagonal \(G\).

## Actual and reverse conditions are different

The actual ordinary second-order condition is
\(\mathbf b^\mathsf T\mathbf c=1/2\); it follows here from
scalar precision. The actual ordinary fifth-order square on
the physical tableau is
\begin{equation}
 \mathbf b^\mathsf T
 \bigl(A\mathbf c-\mathbf c^{\odot2}/2\bigr)^{\odot2}
   =\frac1{20}-\frac1{10}+\frac1{20}=0 .
 \tag{2}
\end{equation}
On every weighted forward stage the quadratic stage defect
is itself zero. Indeed, pure forward stage profiles through size five
follow by induction from the exact size-four return, and
protected weights are transferred only to their pure twins.
This does not constrain the square of a different, reverse
stage vector.

In unit reverse coordinates the actual defect of the chosen
\(L\) is \(g_i=2x_i-1-x_i^2/2\) on every virtual suffix row.
In particular \(g_1=1/2,\ g_2=0,\ g_3=1\) on the old bank,
and \((M\mathbf g)_1=1/2\) at the repeated clock \(1\).
In physical units the weighted **reverse** square is
\[
 \sum_i b_i\,G^4g_i^2
 =\int_0^1(2GY-G^2-Y^2/2)^2\,dY>0 ,
\]
by degree-four scalar precision. This is the square for the prescribed virtual reverse bank, in
physical units. It is neither the forward quantity in (2) nor
a claim about the reverse associated to the contracted tableau. The exact replay encloses it in
\([0.004137900034,0.004137900035]\).

## Exact ordinary order

Weighted forward stages have exact profiles through size
five, so scalar precision pays all ordinary conditions
through that order. At order six, only a root with a single
size-five child can need an additional imperfect feed.
Writing the child's polynomial model as \(f\), let \(h\) be
the difference between its \(D_7\) return and \(f\), of
degree at most four. The extra suffix primitive error is
\((EJ-BE)h\). The weighted transpose and literal reverse
row sums identify the weighted \(BEh\) term with the
quadrature of \((1-c)h(c/G)/G\). Integration by parts
identifies the weighted \(EJh\) term with the same integral.
Both polynomials are paid by the scalar rule. Thus ordinary
order six holds identically, not by interval containment.

Run the [sibling replay](sdirk16-nonsparse-low-order-fixture.py)
with Python assertions enabled. Its sealed-head replay
reconstructs the literal contracted matrix, checks 37
ordinary rooted equations through order six, and separates
18 of the 48 order-seven equations. Exactness of the
satisfied conditions comes from the construction and the
previous integration argument; the arithmetic separation
shows the ordinary order is exactly six.

A separate [order-eight fixture](SDIRK16-NO-PAID-KERNEL-FIXTURE.md)
also shows that one cannot infer a length-three mean-kernel generator
from lower-order rooted accuracy. It fails the order-ten rank tests.
