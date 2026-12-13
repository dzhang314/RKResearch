# A one-sided grade-eleven trim of a single DIRK14 triple

**Exact scope.** Take a real ordinary lower triangular
width-twenty order-fourteen tableau with true ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(f_5=4\), and maximal invariant adjoint \(U=M_3\)
of dimension two. Assume literally that \(U\) is
the zero-sum covector space on a single actual
three-raw class \(S\) at one clock. No terminal
clock or adjacency is presumed. Use grade rooted
size minus one and \(M_j=\operatorname{Ann}E_{13-j}\).
Let \(M_2=\mathbb Rq\), let \(p\) be the physically
last \(q\)-live raw, and let \(r\) be the physically
last member of \(S\setminus\{p\}\). The class condition
pays actual agreement on \(S\) through grade ten.

If
\[
                     G=q_p b_r-q_r b_p\ne0
         \quad\hbox{or}\quad b_p=b_r=0 ,
\tag{1}
\]
there is a real causal width-nineteen trim preserving
all ordinary order-fourteen weights, a contradiction.
The projected rank-degenerate cases and the different
reflected obstruction are stated separately below.

## 1. Exact original reconstruction and triangularity

Let \(\pi_0\) keep all original coordinates except
\(p\), and let \(E\) be its right inverse which
reconstructs the missing coordinate by
\[
                     x_p=-\frac{\sum_{j\ne p}q_jx_j}{q_p}.
\]
The nonzero source \(q_p\) is at the last physical
support of \(q\), so this reconstruction only uses
earlier actual rows; it is unital because \(q^\top
\mathbf1=0\), and commutes with the common clock.
It maps onto \(\ker q^\top\).

By (1) choose \(w\) supported on \(\{p,r\}\) with
\(q^\top w=1,\ b^\top w=0\); these are just the
two displayed linear conditions on the two supported
coordinates. Set
\[
 \pi=\pi_0(I-wq^\top),\quad
 E\pi=I-wq^\top,\quad \pi E=I,\quad
 D=wq^\top,\quad A'=\pi A E,\quad b'^{\mathsf T}=b^{\mathsf T}E .
\]
The equality for \(E\pi\) holds since \(I-wq^\top\)
has range in \(\ker q^\top\). All maps preserve
constant profiles on the class and commute with
the clocks, \(b'^{\mathsf T}\pi=b^\top\), and
\(A'\mathbf1=\pi c\).

The base \(\pi_0 A E\) is lower triangular in the
retained physical order: a row earlier than \(p\)
has zero \(A\) tap to \(p\), and substitution for
\(p\) at all later rows uses only earlier donors.
The remaining term
\[
                   A'=\pi_0 A E-(\pi_0w)\,q^\top A E
\]
changes only the retained row \(r\). Since
\(A^{\mathsf T}q\in M_3=U\), its donor covector
\(q^\top A E\) is supported on the retained members
of \(S\), all at or before \(r\). Thus there is
no upper entry even if \(r>p\). In that case
\(q_r=0\), so \(r\) was not a donor in reconstructing
\(p\). No restriction on physically interposed
rows outside \(S\) has been used.

## 2. The exact remaining tree grades

Let \(\Phi\) denote original rooted stage fields
and compare \(\pi\Phi\) to the smaller stage fields.
The projection is block-local and commutes with
multiplication by a class-constant field.
Every original advanced child field through
grade ten is class-constant. At total grade at most
thirteen at most one advanced factor can vary on
the class, so \(\pi\) commutes with all these original
products. The evolved child satisfies the exact
formula \(\pi A\Phi=A'\pi\Phi+\pi A D\Phi\).
Here \(D\Phi=0\) through grade eleven because
\(q\in M_2=\operatorname{Ann}E_{11}\). Thus the
projected recursion has no difference through
grade twelve. In grade thirteen the only possible
difference, with sign original-minus-smaller,
is \(+\pi A D\Phi_{12}\) at a unary root.
There is no room for another factor or a second
advance of a previous difference in this grade.
At the output this difference is
\(b^\top A D\Phi_{12}\), which is zero. The
[actual \(D_1\) identity](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#1-what-the-original-last-row-operation-does-and-does-not-buy)
is \(b^\top A=b^\top(I-C)\) by full \(E_{12}\),
and \(b^\top(I-C)D=0\) since \(b^\top w=0\)
and \(w\) is clock-local. Ordinary projection of
the output itself is exact by \(b'^{\mathsf T}\pi=b^\top\).
This proves preservation through order fourteen
only. It contradicts the
[original real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).

## 3. A distinct reflected obstruction at proportional weights

If the actual restriction of \(b\) to \(S\) is
proportional to \(q\), it has zero ordinary pool.
In reflected physical order let \(N\) be the
reflected transpose, \(Y\) the reflected clock, and
\(v\) the original ordinary reflected vector.
Take the chronological zero-sum quotient by the
whole \(U\), pooling the three class entries onto
their last reflected raw; write \(\pi_U,E_U\)
for its projection and zero reinsertion.
The omitted part of any \(vP(Y)\) is supported
on \(S\) and is just \(P(\rho)\) times the
original proportional \(q\) component there,
where \(\rho\) is the reflected class label.
Its \(N\)-advance is in \(U\) by the true
\(M_2\to M_3\) advance. Also both actual
reflected primitive differences \(D_2,D_3\)
are in \(U\). Thus with
\(\beta=\pi_U v,\ N'=\pi_U N E_U\),
\[
        N'(\beta Y)=\beta Y^2/2,\qquad
        N'(\beta Y^2)=\beta Y^3/3 .
\]
The lower triangular reflected quotient preserves
scalar moments because the omitted vectors have
zero sum on their clock. A first nonzero reflected
label \(y\) with a retained ordinary-live raw exists
by the scalar quadrature. The histories of the two
inputs above are both zero strictly before it.
At that raw the literal quotient diagonal would
therefore have to be both \(y/2\) and \(y/3\),
impossible. This is not a forward weighted average
with a zero ordinary denominator.

In particular if (1) fails and the entire triple
pool \(B=\sum_{i\in S}b_i\) is zero, the
nonzero restriction \((b_p,b_r)\) is proportional
to \((q_p,q_r)\). The sum-zero condition extends
that proportionality to the third raw, and the
reflected obstruction excludes it.

## 4. A separate adjacent-swap extension of the trim

For clarity in the remaining rank-degenerate
case assume \(G=0,\ (b_p,b_r)\ne(0,0)\) and
\(B\ne0\). Let \(h<r\) be the other retained
triple member. On this class,
\[
              b|_S=\lambda q+B e_h
\]
for a nonzero \(\lambda\), because the two
specified weights are proportional to \(q\).
The equations \(q^\top w=1,\ b^\top w=0\) can
therefore be solved on \(S\) with
\(w_h=-\lambda/B,\ w_r\) free and \(w_p\)
then fixed by \(q_p\ne0\). Use the same reconstruction.

Let \(L=q^\top A E\) on the retained raws.
It is supported on \(\{h,r\}\) and its entries
sum to zero since \(q^\top A\mathbf1=q^\top c=0\).
If \(L=0\), all choices give the triangular base
and the trace comparison of §2. If \(L\ne0\)
and \(h,r\) are adjacent in the retained physical
order, choose \(w_r=(\pi_0 A E)_{r,h}/L_h\)
to zero the lower \((r,h)\) entry of \(A'\).
Only the two class rows and columns were affected;
the only possibly upper entry is then \((h,r)\).
Swap these two adjacent retained coordinates
simultaneously in rows, columns and weights.
Every other physical row is strictly before both
or after both, so its upper-zero relations to
both are unchanged; within the pair the new upper
entry is the former zero \((r,h)\). This is a
lower triangular tableau of the same order,
again a contradiction. More generally the same
swap is causal if all interposed retained raws
\(k\) actually have \(A'_{kh}=A'_{rk}=0\);
no such cancellation is assumed automatically.

Thus the nonzero-pooled, nonadjacent,
nonvanishing-\(L\) rank degeneracy remains unless
its actual interposed taps are cleared. The argument
does not apply to general two-class support and
does not claim a full width-twenty exclusion.
No script, certificate scan or arithmetic run was used.
