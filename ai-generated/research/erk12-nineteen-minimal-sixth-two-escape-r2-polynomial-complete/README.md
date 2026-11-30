# A five-cost backward obstruction excludes the ERK12 polynomial rank-eight two-head chart

**Result.** In real strict width nineteen and ordinary rooted
order twelve, suppose \(f_5=5,f_6=6\), \(r=2,f_4=4\),
\(\dim(W+WC)=8\) for \(W=\operatorname{Ann}(E_6)\), and at
least seven active numerical labels of
\(\ell=bA-b(I-C)\ne0\).
The true grade-four head cannot have a polynomial fit
\(\ell\odot h=\ell G(c)\), \(G\in P_4\).
Together with the
[non-polynomial exclusion](../erk12-nineteen-minimal-sixth-two-escape-r2-nonpoly-complete/README.md),
this removes the entire \(r=2,f_4=4\) two-escape many-label
chart, not other rank geometries or all of width nineteen.
The real interval remains **19–21**.

The reusable obstruction is the following: with the true
minimum adjoints \(L_d=\ell P_{d-1}\) through cost five,
there cannot be two or more quiet living rows with the last
at unit and the penultimate nonunit, if the active physical
successors of the penultimate have individually distinct clocks.
The proof
is purely algebraic under the stated actual word and moment
premises; it uses no positivity of individual weights, no
ratio at the visible terminal, and not even that the deleted
quiet unit is nonterminal.

## 1. Exact word comparison and the five-successor boundary

Use grade equal to rooted size minus one, \(Y=I-C\).
A quiet living row has \(\ell_i=0,\ b_i\ne0\).
For the given chart the
[polynomial-unit result](../erk12-nineteen-minimal-sixth-two-escape-r2-unit/README.md)
already proves that the fit is nonzero, all twelve active
rows have individually distinct clocks, each quiet fibre
has at most one living row, the last quiet living row \(j\)
is at unit, and \(L_5=\ell P_4\).
The \(G\)-weighted quiet quadrature is exact through degree
seven; its positive squared-hull test gives
\(\deg G+2a>7\), where \(a\) counts its living quiet labels.
Thus \(a\ge2\). Use \(i\) for the penultimate quiet living
row, with \(t=Y_i\ne0,\ b_i\ne0\).
The abstract reusable obstruction assumes the penultimate
quiet living clock is nonunit, as is automatic here by
the one-living-row-per-fibre property.

At least five active rows must follow \(i\).
Otherwise the four original
\((\ell Y^k)A,\ 0\le k\le3\), vanish at \(i\) by the
true \(L_{k+2}\); Vandermonde at all later active positions
makes their outgoing \(i\)-column taps zero. The sole later
quiet living weight is at \(j\), where its \(bY\) mark is
zero. This contradicts the genuine
\((bY A)_i=b_i t^2/2\).

For the strict numerical comparison remove only original
\(b=\ell=0\) positions and \(j\).
All positive-cost word states through cost five have form
\(\kappa bY^d+\ell P_{d-1}\) by the
[true word recurrence](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md#1-true-word-states-and-why-all-intermediate-applications-still-transfer)
and the actual minimum \(L_5\). They vanish on all removed
positions, including \(j\) where \(Y_j=\ell_j=0\).
Every subsequent operation on such a state restricts exactly;
words starting with \(Y\) do so from their first step.
For words starting with \(A\) use their original restricted
first advance \(B_1=bY+\ell\), not necessarily equal to
\(bA\) of the comparison. Set \(B_k=B_1 A^{k-1}\) for \(k\ge1\).
These are corrected word reads, not an ordinary tableau-order
claim. All ordinary models of such corrected words are the
true ones: right \(Y\) multiplies by \(Y\) and right \(A\)
takes the reflected primitive \(J\) from zero.
The four \((\ell Y^k)A\), \(0\le k\le3\), also transfer
exactly as \(\ell D_{k+1}(y)\), \(\deg D_{k+1}\le k+1\),
since their inputs are supported on active slots.
The exact globally marked sums
\(\ell Y\mathbf1=\ell Y^2\mathbf1=0,\ bY^2\mathbf1=1/3\)
and the global marked \(bY^2 A\) identity all survive.
No constraint is placed on the error \(B_1-bA\).

Suppose there are exactly five active successors after this
restriction. For \(z_0=e_i\) and \(z_s=A^s z_0\), the corrected
moments are \(\widehat\mu_s=B_s z_0=b_i t^s/s!\),
\(1\le s\le5\), since \(\ell_i=0\).
The four exact \(\ell\)-advance marks make \(z_1\) the
nonzero five-node barycentric column up to scale.
The successive \(z_2,z_3,z_4\) are its successive Newton
tail vectors up to nonzero scale, by strictness and the
exact \(\ell\)-advances. They are nonzero since
\(B_1 z_4=\widehat\mu_5\ne0\).
Here the \(k\)-th successive Newton vector has zero reads on
the first \(k\) nodes and kills \(\ell P_{3-k}\);
no terminal tap \(A^5z_0\ne0\) is assumed.

Put \(D=AY-YA-A^2\); the scalar operator annihilates every
density by \(YJp-J(Yp)=J^2p\).
The actual \(D z_0=(t-Y)z_1-z_2\) is supported on the
five successor positions and kills \(\ell P_2\).
It lies in \(\operatorname{span}(z_1,z_2)\) by dimension.
If its leading coefficient is nonzero, \(B_3D z_0=B_2D z_0=0\)
give \(\widehat\mu_4^2=\widehat\mu_3\widehat\mu_5\) by their
two rows of coefficients. This contradicts the precise
factorial discrepancy \(b_i^2t^8/2880\).
If its leading coefficient is zero, the first successor
has clock \(t\), and \(B_3D z_0=0\) forces \(D z_0=0\).
Then \(D z_1=(t-Y)z_2-2z_3\) is on the last four positions
and kills \(\ell P_1\), hence is in \(\operatorname{span}(z_2,z_3)\).
Its leading coefficient is nonzero since the second successor
has a different clock from the first.
The words \(B_2D A,B_1D A\) at \(z_0\) give the same two
coefficient rows and impossible geometry.
All tests have total cost at most five.
Thus the remaining suffix has \(m\ge6\) distinct active
physical positions and no retained quiet living sites after
\(i\). The literal terminal could have been the removed unit.

## 2. Universal vanishing of the fifth read on a six-node barycentric tail

In any such strict comparison, take a six-position terminal
suffix of active distinct clocks, in primal physical order
\(y_0,\ldots,y_5\). Set \(v_0\) on that suffix with entries
\(1/(\ell_a H'(y_a))\), \(H=\prod_{a=0}^5(X-y_a)\),
and define \(v_j=\prod_{a<j}(Y-y_a I)v_0\).
Thus \(Yv_j=y_j v_j+v_{j+1}\) when a new vector is used.
The \(v_j\) kill \(\ell P_{4-j}\) for \(j\le4\).
All corrected words of cost \(d\le5-j\) are exact on \(v_j\).
The exact \(\ell\)-advance marks and strictness give
\[
                         Av_j=\kappa_j v_{j+1}
                                      \quad (0\le j\le4).    \tag{1}
\]
Indeed it is on the final \(5-j\) positions, and
\((\ell Y^k)A\) for \(0\le k\le3-j\) has degree at most
\(k+1\) after the \(\ell\) factor; marking \(v_0\) with the
\(j\) factors makes degree at most four, so these \(4-j\)
independent rows leave exactly the next Newton line.

We claim \(M_5=B_5v_0=0\). If not, (1) makes
\(\kappa_0,\ldots,\kappa_3\ne0\).
Put \(M_s=B_s v_0,\ z_s=A^s v_0\).
The actual \(D v_0\) is a combination
\(\alpha z_1+\beta z_2\) by (1) and the two Newton
clock identities; its \(\alpha=y_0-y_1\ne0\).
The exact \(B_3 D,B_2D\) comparisons give
\(M_4^2=M_3 M_5\), as above.
The separate paid identities \(B_4Y v_0=5B_5 v_0\)
and \(B_3Y v_0=4B_4 v_0\), using
\(Yv_0=y_0v_0+Av_0/\kappa_0\), give
\[
 (5-\kappa_0^{-1})M_5=y_0M_4,\qquad
 (4-\kappa_0^{-1})M_4=y_0M_3 .
\]
Multiply by \(M_4,M_5\) respectively and subtract.
The geometric identity forces \(M_4=0\), then \(M_3=0\);
\(B_1D v_0=0\) also forces \(M_2=0\).
Consequently \(B_1v_j=0\) for \(j=1,2,3\),
using the nonzero chain coefficients. These are
successive leading divided differences of \(B_1/\ell\)
on the last five, last four, and last three active nodes.
They imply that this normalized row is affine on all
last five: its degree-four interpolant loses its top
coefficient, then degree three and degree two by the
two smaller comparisons. Since \(B_1=bY+\ell\),
the actual \(b y/\ell\) is also affine there, say
\(P(y)=\alpha_0 y+\beta_0\).

Let \(N\) now denote the **unnormalized** strict reverse
transpose of the comparison. The exact global marked rows
are \(N(b y^2)=b y^3/3+\ell R_2(y)\) and
\(N(\ell y^k)=\ell D_{k+1}(y)\) for \(k=1,2\).
On the first four reverse positions the strict donors
satisfy \(b y^2=\ell y P(y)\); the receivers also do.
Dividing the two evaluations by nonzero \(\ell\)
at those four positions gives the degree-three
polynomial identity
\[
         \alpha_0 D_3+\beta_0 D_2=Y^2 P(Y)/3+R_2 .
\]
Thus \(g=y(b y-\ell P(y))\) satisfies \(Ng=y g/3\)
globally. Strictness forces \(g=0\) since \(g\)
automatically vanishes where \(y=0\).
Its genuine sum, however, is \(1/3\) by
\(bY^2\mathbf1=1/3,\ \ell Y\mathbf1=\ell Y^2\mathbf1=0\).
Contradiction. This proves \(B_5v_0=0\) without requiring
any last ordinary-to-\(\ell\) ratio or a support condition
on the first-advance error.

## 3. A backward propagation kills the fourth read on every longer active suffix

Return to the \(m\ge6\) actual active successors of \(i\),
and set \(J_0=m-5\). Use the Newton vectors
\(w_0,\ldots,w_{m-1}\) for that entire suffix, beginning
with the \(m\)-node barycentric vector, multiplying by
successive primal clock factors as before.
The exact suffix subspace
\[
                    V=\ker(\ell P_3)|_{\rm suffix}
                      =\operatorname{span}(w_0,\ldots,w_{J_0})
\]
denotes the columns supported in the suffix and killed by
the displayed rows. For \(j\le J_0-1\), \(Aw_j\) is
in the span of the **later** \(w_{j+1},\ldots,w_{J_0}\)
because the output is supported after the first read,
and the four \(\ell\)-advances kill it (each resulting
degree before the \(j\) factors is at most four, and
\(j+4\le m-2\)).
The vector \(w_{J_0-1}\) is exactly the barycentric vector
on the final six active positions: the earlier factors
cancel in its denominator.
On that local suffix use (1) and §2.
Writing \(k=J_0-1\), \(Aw_k=\kappa_k w_{k+1}\) and
\(Aw_{k+1}=\kappa_{k+1}w_{k+2}\).

First \(B_4w_{k+1}=0\). Otherwise
\(0=B_5w_k=\kappa_k B_4w_{k+1}\) forces \(\kappa_k=0\),
hence \(B_4w_k=0\). The paid \(B_4Yw_k=5B_5w_k\)
then contradicts \(B_4w_{k+1}\ne0\).
Next \(B_4w_k=0\).
Otherwise \(B_4w_k=\kappa_k B_3w_{k+1}\ne0\)
forces \(\kappa_k\ne0,\ B_3w_{k+1}\ne0\); the latter
forces \(\kappa_{k+1}\ne0\) by its own \(A\)-step.
Thus \(B_4w_{k+1}=\kappa_{k+1}B_3w_{k+2}=0\)
makes \(B_3w_{k+2}=0\).
Now \(D w_k\) has only \(w_{k+1},w_{k+2}\) terms
by their exact Newton steps. Its \(w_{k+1}\)
coefficient \(\kappa_k(y_k-y_{k+1})\ne0\) makes
\(B_3D w_k\ne0\), contrary to its paid cost-five zero.

Suppose \(B_4\) is not zero on \(V\), and let \(j_*\)
be the largest index with \(B_4w_{j_*}\ne0\).
By the preceding two vanishings \(j_*\le J_0-2\).
Then \(B_5w_{j_*}=B_4Aw_{j_*}=0\) by the strict later
span. The paid \(B_4Yw_{j_*}=5B_5w_{j_*}\) sets
\(y_{j_*}=0\). The paid \(B_3Yw_{j_*}=4B_4w_{j_*}\)
therefore yields \(B_3w_{j_*+1}\ne0\).
For \(j_*+1\le l\le J_0-1\), the exact
\(B_3Yw_l=4B_4w_l=0\) propagates
\[
                         B_3w_{l+1}=-y_l B_3w_l\ne0.
\]
Each \(y_l\ne0\) by distinctness from \(y_{j_*}=0\).
In particular both \(B_3w_{J_0-1}\) and \(B_3w_{J_0}\)
are nonzero. Since \(Aw_{J_0-1}=\kappa_{J_0-1}w_{J_0}\),
the first makes \(\kappa_{J_0-1}\ne0\) and the second
then makes \(B_4w_{J_0-1}\ne0\), a contradiction.
This proves \(B_4|_V=0\).

The actual \(A e_i\) belongs to \(V\) by strictness and
the four paid \(\ell\)-advance marks at the quiet site.
But the actual corrected read
\(B_5 e_i=B_4 A e_i=b_i t^5/120\) is nonzero.
This excludes the polynomial chart at every fit degree.
The proof uses only the actual adjoint word budget, not an
order assertion on a tableau with the unit deleted.

[SaturatedQuietTail.lean](SaturatedQuietTail.lean) kernel-checks
the graded bounds, propagation, and exact scalar steps in stock
Lean. The real-rank ingress and tableau proof are written.
