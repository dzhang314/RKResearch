# The noninvariant-third two-pair DIRK14 chart has a short physical suffix and an exact grade-nine trim

**Exact scope.** Consider the original real ordinary
width-twenty lower triangular order-fourteen tableau
with actual ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
 f_5=4,\quad f_4=3,\quad K=M_3\ne U,\quad\dim U=2 .
\]
Use grade rooted size minus one and
\(M_j=\operatorname{Ann}E_{13-j}\). Retain specifically
the [two distinct clock pairs](../dirk14-width-twenty-low-nineteen-fourth-double-rank-two-noninvariant-third-signed-local-trace/README.md#3-the-fourth-three-subcase-and-its-actual-suffix-test)
of \(U\). Write \(\{e,p\}\), \(e<p\), for the actual
pair supporting \(q\in M_2\), and \(\{f,r\}\), \(f<r\),
for the other pair supporting \(u\). Their labels are
distinct; all inequalities on raw indices are physical.
The original rows agree within each class through
grade nine. Write \(k=A^{\mathsf T}q\).
The actual strips are
\[
       K=\operatorname{span}(q,k),\qquad
       M_{4+j}=U+k\mathcal P_{1+j}(C)\quad(0\le j\le2).
\]
In particular the actual raw support of \(k\) ends no
later than \(p\). In this statement “off-core” means
outside the four physical pair raws, even if the
numerical clock is shared.

In this scope every ordinarily weighted off-core raw
after \(p\) is at forward clock one, and there is at
most one. No ordinarily unweighted off-core raw can
come after \(p\). Thus if \(f<p\), \(p\ge18\); if also
\(r<p\), \(p\ge19\). If \(p<f\), the only surviving
ordinary pool at the other pair is a nontrivial zero
pool and \(p\ge17\), with the two other pair raws and
at most one weighted off-core raw following it.
For \(p=17\) and an off-core literal terminal, the
forced final order is \(p=17,f=18,r=19,s=20\).
If \(p>17\) in this separated case, the two later
pair raws force \(p=18,f=19,r=20\).
These are scoped exclusions and support conditions,
not a bound for any other rank tuple.

## 1. The actual head-free suffix

Use the reflected causal quotient by \(U\) only for
the following linear reads. For a zero-sum pair it
eliminates the earlier reflected member and retains
the ordinary sum on the later reflected member.
Write \(\pi,E,Q=I-E\pi\) for projection, zero reinsertion
and omission, \(N\) for the original reflected
transpose, \(Y\) for the reflected clock, and
\(v\) for the original reflected ordinary weight.
The quotient operator is \(N'=\pi N E\) with retained
ordinary weight \(\beta=\pi v\). It preserves scalar
moments, and \(\pi\) preserves a zero on any strict
reflected initial segment, since only earlier pivot
coordinates are subtracted.

For \(\ell=1,2\) the original discrepancy is
\(D_{\ell+1}=N(Y^\ell v)-Y^{\ell+1}v/(\ell+1)\).
In the retained equation its correction is exactly
\[
 N'(Y^\ell\beta)-Y^{\ell+1}\beta/(\ell+1)
     =\pi D_{\ell+1}-\pi NQ(Y^\ell v).
\]
The first term comes from \(K=\operatorname{span}(q,k)\).
The second uses \(Q(Y^\ell v)\in U\) and
\(NU\subset M_5=U+k\mathcal P_2(C)\).
After projecting \(U\) away, both vanish on the
retained physical suffix strictly after \(p\),
because \(q,k\) are literally zero there and this
is an initial segment in reflected order.
If a nonzero reflected label with actual retained
ordinary-live entry occurred there, take its first
such reflected row. Both \(Y\beta,Y^2\beta\) have
zero strict histories at that row (earlier weighted
zero clocks also contribute zero). The original
quotient diagonal would have to be its nonzero
label divided by both two and three. Thus no
such weight occurs.

An off-core raw after \(p\) was not projected or
pooled. So a nonzero original ordinary weight there
requires \(c_i=1\). If both other-pair raws are
after \(p\), its actual ordinary pool must be zero
unless its clock is one. These statements are about
the stated retained support; when the pair straddles
\(p\) they do not set the removed member's weight
to zero.

Every off-core raw \(i>p\) has its actual axis
\(e_i\in E_7\) by \(M_6=U+k\mathcal P_3(C)\).
At a weighted axis \(F_6\) vanishes by the true
\(6+7=13\) Gram, hence \(F_7=F_6+CF_6\) vanishes
there as well. There cannot be two such weighted
axes at one clock: the faithful original \(E_7\)
scalar model of one would give both one and zero
at the same label. Thus there is at most one
weighted off-core raw after \(p\).
An unweighted such axis is pure \(F_6\):
its \(E_7\) scalar model is orthogonal to
\(\mathcal P_6\), hence a multiple of \(L_7\),
and it vanishes at the distinct literal first row
of clock zero. This makes it pure \(F_7\), and its
clock eigenvector property puts it in the true
\(F_6\) clock-exit kernel. These original facts
are the [shared forward flags](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#2-shared-forward-flags-and-the-genuine-exterior-axes);
they use neither visibility nor a terminal mark.

In fact there is no unweighted off-core raw after
\(\max(p,f)\). If there were, choose the last such
\(i\). Its \(A e_i\in F_7\) has zero reads at all
later weighted off-core axes, and there is no
later unweighted off-core raw by choice. Neither
\(q\)-pair row is later. If \(r\) is later, then
\((A^{\mathsf T}u)_i=0\) by \(M_5=U+k\mathcal P_2\)
at this actual off-core column; the earlier \(f\)
has no tap to \(i\), so \(A_{r i}=0\) as well.
Thus its column has only a possible diagonal.
Since \(b_i=0\), literally delete its row and
column without changing any elementary weight.
This contradicts the
[original real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).
In particular, when \(f<p\) this already gives
the stated bound on \(p\). If the literal terminal
is off-core and after \(p\), it is a genuine
weighted clock-one \(E_7\) mark; this result does
not invoke a terminal-mark theorem from a
different invariant rank.

## 2. A class fold needing only true equality through grade nine

Use ordinary weighted averaging of the actual
\(\{f,r\}\) pair if its ordinary pool \(B_u\ne0\),
or any row average of sum one if both weights
literally vanish. Let \(\pi\) be this averaging
and let \(E\) duplicate the common representative
in the old pair, \(D=I-E\pi,\ P_0=E\pi\).
The construction of the
[class fold](../dirk14-width-twenty-low-nineteen-fourth-double-rank-two-invariant-third-fifth-four-class-fold/README.md#2-causal-class-averaging-preserves-order-fourteen)
gives the smaller \(A'=\pi A E\),
\(b'^{\mathsf T}=b^\top E\), and clock commutation.
The present argument needs only \(D E_9=0\) plus
the exact guards
\[
                     b^\top D=q^\top D=k^\top D=0
\tag{2}
\]
and triangularity of \(A'\). It also applies to
dropping a single unweighted member with a
genuine same-clock earlier reconstruction.

For clarity the nested projections and remaining
sample grades are as follows. In an original root
product each advanced factor agrees on the pair
through grade nine, and a nonconstant factor
first has grade at least ten. At total grade at
most thirteen at most one such factor occurs.
Thus projection commutes with the original
products (other factors multiply a class
constant), and the direct projected child
correction is \(+\pi A D\Phi\).
It first occurs at advanced grade eleven,
from a child of grade ten. Propagated errors
are therefore at least grade eleven and cannot
occur twice in one product through grade
thirteen. The possible contexts around this
one advance are no further operation, one
unary or clock multiplication, two unary,
one unary and one clock multiplication in
either order, or a degree-two complement.
At remaining grade at most two this last
complement is a scalar multiple of \(c^2\):
children give two leaves or a one-step chain,
and true \(C(2)\) is preserved in the exact
low grades of the recursion. There is no
other rooted context in this budget.

In forward coordinates put \(Y=I-C\). The original
adjoints are \(D_1=0\) by full \(E_{12}\),
\(D_2\in\mathbb Rq,\ D_3\in K\), with
\(D_j^{\mathsf T}=b^\top Y^{j-1}A-b^\top
Y^j/j\), as in the
[original adjoint ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#1-what-the-original-last-row-operation-does-and-does-not-buy).
Multiplying by \(D\), the seven original weighted
contexts are
\[
\begin{array}{c|l}
 b^\top A D &0\\
 b^\top A^2D &D_2^{\mathsf T}D\\
 b^\top C A D &-D_2^{\mathsf T}D\\
 b^\top A^3D &D_2^{\mathsf T}A D+\tfrac12D_3^{\mathsf T}D\\
 b^\top A C A D &D_2^{\mathsf T}D-D_3^{\mathsf T}D\\
 b^\top C A^2D &D_2^{\mathsf T}D-D_2^{\mathsf T}A D-\tfrac12D_3^{\mathsf T}D\\
 b^\top C^2 A D &-2D_2^{\mathsf T}D+D_3^{\mathsf T}D .
\end{array}
\]
These identities follow by substituting
\(b^\top A=b^\top Y\) and \(C=I-Y\), and dropping
\(b^\top Y^jD=0\) by clock commutation.
All right sides vanish by (2) and \(A^{\mathsf T}q=k\).

The smaller weighted contexts insert \(P_0=I-D\)
between consecutive original advances, and with
clock factors \(P_0\) commutes with \(C\).
For \(A^3\) the exact lifted word is
\(b^\top A P_0 A P_0 A D\). Removing the first
\(P_0\) is exact because \(b^\top AD=0\), including
the term with both omitted projections. Removing
the second is exact because \(b^\top A^2D=0\).
For \(A C A\) the omitted correction contains the
factor \(b^\top AD=0\); for \(C A^2\) it contains
\(b^\top C A D=0\). The shorter words give the
same checks and there is no inner omission in
\(C^2 A\). Thus no projected remainder of grade
eleven, twelve or thirteen is left. Ordinary
projection of the original output is exact by
\(b'^{\mathsf T}\pi=b^\top\). This proves order
fourteen for the smaller triangular tableau and
gives the width-nineteen contradiction.

Apply this when \(p<f\) and \(B_u\ne0\) or both
individual weights vanish. The earlier
representative at \(f\) is causal: every strictly
interposed off-pair \(i\) is after \(p\), and
\((A^{\mathsf T}u)_i=0\) there by the strip.
Since \(A_{fi}=0\), this forces \(A_{ri}=0\).
Thus the later row can be averaged at the earlier
position without upper entries, and (2) follows
from the actual support of the omitted pair.
This rules out those mass alternatives.
Independently, if \(b_r=k_r=0\) then dropping
\(r\) and reconstructing from earlier \(f\)
is causal without any interposition hypothesis;
\(q_r=0\) as well, so (2) again applies.

## 3. The separated zero-pool trim

It remains to exclude an unweighted off-core raw
after \(p\) when \(p<f\) and \(B_u=0\). The maximal
clock-invariant pure subspace \(Z\subset F_6\) has
dimension at most two in this \(f_4=3,f_5=4\)
setting. Indeed \(F_5=F_4+CF_4\),
\(F_6=F_5+CF_5\), and \(F_6\) is noninvariant.
If \(\dim Z=5\), then \(F_6=Z\) would be invariant, already excluded.
If it has dimension four, \(F_5\) cannot fill
the \(F_6/Z\) quotient (else \(C F_6\subset F_6\));
so \(F_5=Z\), also impossible.
For dimension three, the same quotient argument
and the rank-four \(F_5\) first give \(Z\subset F_5\)
with a one-dimensional image. The \(F_4\) image
cannot fill that image, since then \(C F_5\subset F_5\);
hence \(F_4=Z\), again impossible. The forward
step equalities and noninvariances are the
original detector facts paid in the
[signed local trace and class companion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-two-noninvariant-third-signed-local-trace/README.md).

The actual pair indicator \(1_{\{f,r\}}\) lies in
\(E_7\): every \(U\) component sums to zero there,
and \(k\) vanishes on the whole pair after \(p\).
This clock-local vector has zero ordinary mass,
so the same anchored pure test in §1 puts it in
\(F_6\). Each possible unweighted off-core axis
after \(p\) is another independent invariant
pure direction. Thus there can be at most one
such raw \(i\). If it exists, set
\[
                            W=\operatorname{span}(e_i,1_{\{f,r\}}).
\]
This space is killed by the actual ordinary weight.
Both displayed generators are in \(F_6\), so their
advances are in \(F_7\), and by causality their
earlier coordinates through \(p\) are zero.
Outside the two generators' support the only
possible later raw is the weighted off-core
clean, where both pure advances vanish.
The remaining values on the two pair raws are
equal: \(u^{\mathsf T}A e_i=0\) by actual \(M_5\)
support and \(u^{\mathsf T}A1_{\{f,r\}}=0\) by the
zero sum of \(U\) on that pair and \(k=0\) there.
Thus \(AW\subset W\), without a claim about equal
diagonals or individual original taps.

There are at least five distinct clock labels of
actual support of \(k\) at physical raws \(\le p\).
Indeed \(U+k\mathcal P_4(C)\) is independent
modulo \(U\): the next dependence would make the
actual \(M_6=U+k\mathcal P_3(C)\) invariant.
Now select any three distinct such clock labels
at actual earlier raws and reconstruct the
coordinate \(i\) by their affine polynomial
interpolation of \(1,X,X^2\) at \(c_i\).
Let \(\pi_0\) drop \(i\), and \(E_0\) reinsert
this interpolated coordinate. The physical
\(\pi_0 A E_0\) is lower triangular because
the substituted donors are earlier than \(i\).
Its ordinary output is \(b^\top E_0\).
The defect \(D_0=I-E_0\pi_0\) has range in
\(\mathbb R e_i\subset W\) and kills true \(E_2\)
by original \(C(2)\). Thus the difference
between an original stage field and the lift of
its smaller counterpart starts at grade three.
We do not presume that this interpolation
preserves arbitrary products or commutes with
the clock.

Induct on each original rooted grade through
thirteen. For a child, its already proved
difference lies in \(W\), so its advanced
difference does too, by \(AW\subset W\),
and a nonzero such factor has grade at least
four. In the expansion of the product
difference every term contains one or more
such factors. Off the support of \(W\) the
term vanishes. On the two actual pair raws
these difference factors are constant.
An original advanced factor that varies
between the two pair raws has grade at
least ten, by their true \(E_9\) equality.
It cannot be a distinct factor in a term
containing a grade-four difference at total
grade at most thirteen. Thus all the other
factors in the term are constant there as
well, even when the term has several
difference factors. The product difference
lies in \(W\). Actual coordinate restriction
\(\pi_0\) is multiplicative, so the full lifted
stage difference is this product difference
after \(E_0\pi_0=I-D_0\), plus \(D_0\) of
the original rooted field; both belong to
\(W\). The base and low grades agree by
the interpolation and genuine root recursion.
This proves the induction. Since \(b\) kills
\(W\), all order-fourteen weights are
preserved, a width-nineteen contradiction.

This removes the last possible unweighted
off-core raw in the separated suffix. The
counts in the statement now follow: at
most the two actual pair raws and one
weighted exterior can follow \(p\), with
the literal outside-terminal layout as
stated only in that case. These arguments
leave other earlier placements open. No
arithmetic replay or unrestricted stage
bound is asserted.
