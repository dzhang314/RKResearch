# Clear-direction and zero-signed-row refinements of the single-triple DIRK14 trim

**Exact scope.** Keep the original real order-fourteen
width-twenty rank tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(f_5=4\), \(K=M_3=U\) of dimension two, with \(U\)
the zero-sum bank on a single physical same-clock
triple. Use the notation of the
[one-sided triple trim](../dirk14-width-twenty-low-nineteen-fourth-double-rank-two-invariant-third-single-triple-one-sided-trim/README.md):
\(q\) spans \(M_2\), \(p\) is the last \(q\)-live
raw, \(h<r\) the two other retained class raws,
\(G=q_pb_r-q_rb_p\), and \(B\) the ordinary
triple pool. We treat two additional conditions in
the remaining rank-degenerate scope; neither
condition is inferred merely from equal clocks.

## 1. One clear interposed direction suffices

Use the rank-degenerate setup \(G=0\),
\((b_p,b_r)\ne(0,0)\), \(B\ne0\). Then
\(b|_S=\lambda q+B e_h\) on the triple.
The reconstruction \(E\) of \(p\) by \(q\)
uses earlier donors. The choice of \(w\)
supported on the triple with \(q^\top w=1\),
\(b^\top w=0\) fixes \(w_h=-\lambda/B\)
but leaves \(w_r\) arbitrary, with \(w_p\)
determined. Put \(\pi=\pi_0(I-wq^\top)\)
and \(A'=\pi A E\), with \(\pi_0\) dropping
\(p\). The possible upper entry of \(A'\)
is only in physical row \(h\), column \(r\);
its correction from the triangular base
is supported on \(\{h,r\}\times\{h,r\}\).
Let \(L=q^\top A E\), supported on these
two coordinates. The case \(L=0\) is already
triangular. Otherwise \(L_h=-L_r\ne0\).

Assume at least one of the following actual
conditions holds for **every retained raw**
\(k\) strictly between \(h\) and \(r\):
\[
               A'_{r k}=0 \text{ for all such }k ,
        \qquad\text{or}\qquad
               A'_{k h}=0 \text{ for all such }k .
\]
These conditions do not depend on \(w_r\),
as the correction has no outside row or
column. The actual \(2\times2\) class block
of \(A'\) is its base block minus
\((w_h,w_r)^{\mathsf T}L\). Its determinant is
affine in \(w_r\) and its trace has nonzero
slope \(-L_r\). The discriminant is therefore
a real quadratic with positive leading
coefficient \(L_r^2\); choose a real \(w_r\)
for two distinct real eigenvalues. At least
one of the two real eigendirections is
not the line of the unit \((1,1)^{\mathsf T}\).
Choose a nonzero vector \(t_2\) on that line
of eigenvectors and \(t_1=\mathbf1-t_2\).
These are independent, so the matrix
\(T=(t_1,t_2)\) is invertible with \(T\mathbf1
=\mathbf1\), and its conjugated class block
is lower triangular (its second column
uses the invariant direction). Extend \(T\)
by identity on the outside raws.

If the first clear condition holds, place
both synthetic coordinates at the early
edge of the interval. Before this move
the earlier row \(h\) already has zero
taps to strictly interposed columns; the
first condition makes both rows have zero
taps there, including after the change of
basis. Outgoing taps to interposers are
now directed forward. If the second
condition holds, place both synthetic
coordinates at the late edge. Every
interposed row already has zero tap in
column \(r\), so the second condition
makes both class column coefficients zero
there, also after the change. Incoming
taps from interposers are then directed
forward. Every external raw outside this
interval precedes both class coordinates
or follows both; the corresponding whole
zero row/column blocks are preserved by
their linear combinations and by the
move. The triangular internal block
therefore gives a causal smaller tableau.

The new maps are \(T^{-1}\pi\) and \(ET\),
relabeled by that physical order. Their
composition \(E\pi=I-wq^{\mathsf T}\) is
unchanged. Both maps preserve a constant
value on the class and commute with the
clock, by \(T\mathbf1=\mathbf1\). Thus the
actual low-grade factors in the existing
tree comparison are still class-constant,
and at most one varying factor fits the
grade-thirteen product budget. The
one-sided trim proof applies to these
maps without modification, including
\(b^\top w=0\) and the unary grade-thirteen
output cancellation. **No general tableau
similarity invariance is used.** This is
an actual width-nineteen contradiction.

## 2. The retained late raw cannot have zero signed coordinate

If \(q_r=0\) in this same rank-degenerate
case, \(G=0\) and \(q_p\ne0\) give \(b_r=0\).
Delete physical raw \(r\), reconstructing
it from its earlier class member \(h\)
with no average or sign assumption.
This is causal even if \(p\) is physically
later than \(r\): the only redirected
column at \(r\) moves to \(h<r\), and
all other retained rows stay in order.
The omitted projection is
\(D=e_r(e_r-e_h)^{\mathsf T}\).
It kills the actual \(E_{10}\) because the
two raws are in the same proven class,
commutes with their same clock, and
\(b^{\mathsf T}D=q^{\mathsf T}D=0\).
The [original degree-ten fold
comparison](../dirk14-width-twenty-low-nineteen-fourth-double-rank-two-invariant-third-fifth-four-class-fold/README.md#2-causal-class-averaging-preserves-order-fourteen)
therefore preserves all order-fourteen
weights, since its possible remaining
grade-thirteen \(D_2\) reads vanish.
This again contradicts width nineteen.

The remaining rank degeneracy is not
excluded: it has \(q_p,q_r,b_p,b_r,B\ne0\),
\(L\ne0\), and genuinely nonzero actual
interposed taps in both specified
directions (not necessarily at the same
raw). No computation or unrestricted
stage-count claim is made.
