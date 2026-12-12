# Eight physical rows through the second reverse proper witness

**Scope.** Take an original real ordinary lower triangular twenty-stage
method of order fourteen with
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\).
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the largest clock-invariant subspace of \(M_4\).
Assume \(\dim U=3\) and that every reflected clock in its support
is nonzero. In the causal \(U\)-quotient let \(i_a,i_b\) be the actual
first two witnesses of distinct proper scalar labels \(a,b\).

For each original reflected prefix \(I_t\) of length \(t\le i_b\),
put \(r_t=\dim(U|_{I_t})\) and let \(d_t\) be the number of these
two witnesses already reached. Then
\[
 Z_t=\{f\in E_7:\operatorname{supp}f\subset I_t\}
\]
is an actual \(A,C\)-invariant subspace of \(F_6\) of dimension
\(t-r_t-d_t\le3\), using forward indexing for \(A,C\).
In particular \(i_b\le8\). In the two-proper-core outside-first
late extra-pivot chart \(i_a<j<i_b\), the two \(K=M_3\) pivots
are before \(i_a\), and the third actual \(U\) pivot is \(j\);
there \(i_b=5+\dim Z_{i_b}\), with \(i_a\le6,\ j\le7\).
The general cap does not assume this \(K\) symmetry or a late pivot.

**Separate two-proper-core consequence.** If \(U\) uses at most two
proper numerical clocks, at most \(f_4-2\) raw rows through \(i_b\)
are off the physical support of \(M_6\). There are none at
\(f_5=3\), and at most one at \(f_5=4\).
This counts actual rows, not numerical pools. The rank window is
not excluded.

## 1. A true invariant pure space on each physical prefix

Use \(N,Y,v\) in reflected chronology. Write \(\pi,E,Q=I-E\pi\)
for the same-clock causal quotient, zero reinsertion and omitted
projection of \(U\), \(N'=\pi N E\), \(v'=\pi v\), and \(h\) for
the quotient moving head. The [original bands and firstness](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md)
give \(M_{4+d}=U+\xi\mathcal P_d(Y)\), \(0\le d\le2\);
choose \(\xi=Eh\), which changes the head by a member of \(U\)
and hence leaves these bands unchanged. Every retained head-live
row before \(i_b\) is a scalar-live \(a\)-row, and both actual
witnesses are head-live. The [proper-core first-zero exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-four-label-prefix-zero-sink/README.md)
forbids a true weighted reflected zero before \(i_b\).
A reflected-zero coordinate is untouched by \(U\), so the same
is true of retained scalar entries. Consequently all nonzero
retained scalar entries before \(i_b\) are at \(a\).

For \(P(x)=x-a\), the true degree-one primitive discrepancy
belongs to \(M_2\subset U\), and its projected omitted-input
correction is \(-\pi NQ(vP)\in h\mathcal P_1\). The scalar input
\(v'P\) is zero through every row strictly before \(i_b\).
Thus at **every** retained \(a\)-row there, the error
\(-v'_i JP(a)\) is the same scalar multiple of \(h_i\);
\(JP(a)=-a^2/2\ne0\). This proves one common ratio \(v'_i/h_i\)
when live, and the scalar identity also holds on their zero-head
copies. At the single row \(i_b\), take its actual ratio
\(v'_{i_b}/h_{i_b}\), whose entries are both nonzero. All other
retained rows through \(i_b\) have both entries zero.
An affine polynomial \(L\) interpolating the two ratios gives
the exact **prefix** identity
\[
           v|_{I_{i_b}}=(Qv+\xi L(Y))|_{I_{i_b}} .
\tag{1}
\]
This is not a global identity between the scalar vector and the head.
In particular it accounts for the lone \(b\) coordinate and also
for zero-weight, zero-head retained raws.

On this physical prefix the reinserted \(\xi\) is supported at
only \(a,b\); it vanishes at all deleted pivots. Any power of the
clock on the right side of (1) preserves the \(U\) term and, on
the head term, can be represented by affine interpolation on
\(a,b\). Thus the restriction of **every** \(vP(Y)\), \(P\) a
polynomial, is in the restriction of \(M_5\).
Likewise every clock multiple of a member of \(M_6\) has
restriction on \(I_t\) of the form \(U+\xi\mathcal P_1\).
For \(f\in Z_t\), the first fact gives zero ordinary clock moments
of all degrees, and the second gives \(Cf\in Z_t\).

The literal initial forward row is not in \(I_{i_b}\): the full
quotient has at least four distinct proper scalar-live labels.
Indeed it retains all scalar moments, since the removed invariant
\(U\) kills summation and hence all polynomial-clock sums. A list
of at most three proper labels could not integrate the nonnegative
polynomial \(x^2\prod(x-x_i)^2\) of degree at most eight.
So at least one retained proper witness comes after \(i_b\) in
reverse order. On the [true direct scalar \(E_7\) split](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags),
a member of \(Z_t\) consequently has its scalar model anchored
at the literal initial forward zero. Write that model \(xR(x)\),
\(\deg R\le6\). The zero clock moments through degree six give
\(\int_0^1 xR^2=0\) by pairing with \(R\), so the model is zero,
and \(Z_t\subset F_7\). Its invariant span lies in \(F_6\), the
kernel of the clock exit from \(F_7\) by the actual unit pure step.
Because \(I_t\) is a forward suffix and \(A F_6\subset F_7\),
\(A Z_t\) is again in \(E_7\) and supported on \(I_t\), hence
\(A Z_t\subset Z_t\).

On \(I_t\) the \(d_t\) distinct live head labels contribute
\(d_t\) dimensions independently of \(U|_{I_t}\). Indeed the
head vectors vanish on the actual \(U\) pivots in that prefix.
A vector of \(U\) matching one of them must then vanish on
the whole prefix by chronological pivot elimination. Distinct
head labels are independent by polynomial interpolation.
So \(M_6|_{I_t}\) has rank \(r_t+d_t\), giving the dimension stated.

For clarity the true forward invariant-space budget is as follows.
If \(Z\subset F_6\) is any clock-invariant space, eliminate it by
earliest same-clock pivots in forward order. The projected scalar input is \(P(C')\beta\), with \(\beta\) the
projection of the unit.
It has the genuine scalar integration functional because \(b\)
kills the deleted pure space; there are at least three distinct
proper scalar-live labels (test \(x^2\prod (x-x_i)^2\) if there
are at most two). Take the physical first three, \(a_1,a_2,a_3\).
The three-dimensional polynomial family
\(x\prod_{k=1}^3(x-a_k)\mathcal P_2\) vanishes as a scalar input
through their third witness. The projected primitive discrepancy
lies in the projection of \(F_7\): the input degree is at most six,
and the correction advancing an omitted member of \(Z\) is in
\(A F_6\subset F_7\). Its three evaluations on those witnesses
are independent, since a primitive in the kernel would have double
roots at \(0,a_1,a_2,a_3\) in degree at most seven. Thus the
exit rank \(f_7-\dim Z\) is at least three. Here \(f_7=6\),
so \(\dim Z\le3\). This is the Hermite cap of the true low-rank
forward ingress, with no local fibre allocation imposed.

The resulting \(i_b\le8\) is physical. The extra-pivot statements
in the specified narrow late chart follow from the
[actual late-pivot proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-two-proper-core-outside-first-late-pivot/README.md#1-the-actual-first-proper-outside-row-pays-both-local-ratios):
all three \(U\) pivots are paid before \(i_b\), and \(i_a<j<i_b\).
No such equality of \(r_t\) is needed for the general cap.

## 2. Count physical off-support axes using a separate leading-rank test

Assume now at most two proper clocks in \(U\). The actual ordinary
weighted labels on \(I_{i_b}\) are contained in those two plus
\(a,b\), by (1). Globally there are at least seven distinct
nonzero-weight numerical labels: otherwise the square of the
product of all weighted label factors has degree at most twelve,
positive integral, and zero quadrature. These are labels with a
nonzero raw weight; no sign condition or absence of cancellation
is used. Hence the rows strictly before \(I_{i_b}\) in **forward**
order contain at least three distinct weighted labels, of which
at least two have nonzero forward clock \(c_i\).

The restriction of \(F_4\) to this leading forward crop has rank
at least two. To see this, the original \(C(2)\) gives the true
cubic \(g=A c^{\odot2}-c^{\odot3}/3\) as generator of \(F_3\).
At the first nonzero forward clock in the crop the literal
\(C(2)\) read gives \(A_{ii}=c_i/2\), hence \(g_i=c_i^3/6\ne0\).
The crop's leading principal matrix and clock are the true
restrictions on this prefix, by actual lower triangularity.
If \(F_4\) restricted to it had rank one, it would equal
the restricted \(F_3\) line \(W\), and both its actual operator
and clock would preserve \(W\) by \(A F_3,C F_3\subset F_4\).
Eliminate \(W\) by causal same-clock pivot projection. Since
its actual support is a single clock and the crop has at least
two distinct nonzero clocks, a nonzero clock different from
its support still has scalar base one there. The projected
primitives of \(x,x^2\) are exact: the original crop defects
lie in its \(W\) and the omitted input advances inside \(W\).
At the first nonzero-clock scalar-live projected row their
strict inputs vanish, even if a clock-zero input was live.
The same actual projected diagonal would therefore have to be
both \(c_i/2\) and \(c_i/3\), impossible. This uses the true
primitive defect of the original method and its crop, not an
order assertion for the shortened crop.

A raw row \(i\in I_{i_b}\) off the support of \(M_6\) is a
literal axis \(e_i\in Z_{i_b}\) and is unweighted by (1).
Since \(A Z_{i_b}\subset Z_{i_b}\), its actual column
\(w_i=Ae_i\) lies in \(F_6\). If its evaluation on \(E_4\)
were in the span of strictly earlier forward evaluations, choose
the relation \(\eta\) ending at \(i\) with
\(\eta_i=1,\ \eta^{\mathsf T}E_4=0\). Then
\(A-w_i\eta^{\mathsf T}\) is lower triangular, has the same
clocks, and kills the entire \(i\)-column. Its target rows
start **at or after** \(i\); a zero original diagonal is not
needed. The [grade-four-source pure update](../dirk14-width-twenty-low-nineteen-fourth-double-four-label-prefix-zero-sink/README.md#3-the-weaker-source-relation-still-preserves-all-true-ranks)
preserves every rooted output through grade thirteen, by the
differences in the old \(F_j\). No rank preservation of the
smaller tableau is needed. Removing the zero-column, zero-weight
row changes no other stage equation or output. This gives an
actual real order-fourteen width-nineteen tableau, forbidden
by the [unrestricted width-nineteen theorem](../dirk14-width-nineteen-original-complete-audit/README.md).

Thus every off-support raw must have an \(E_4\) witness supported
at or after its own forward row with a nonzero value there.
Such a witness belongs to \(Z_{i_b}\subset F_6\), and
\(E_4\cap F_6=F_4\) by the unique grade-six scalar split.
The witnesses for distinct rows are independent by their distinct
first nonzero forward positions, and are all in the kernel
of restricting \(F_4\) to the leading crop. The proved leading
rank at least two bounds their count by \(f_4-2\). With the
[true pure rank growth](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives),
\(f_4=2\) at \(f_5=3\), and \(f_4\le3\) at \(f_5=4\).
This excludes literal unsupported interpositions in the narrower
fifth-rank-three chart, and permits at most one at fifth rank
four. It does not identify unequal raw rows on the same clock
or require that all unseen core partners be present by \(i_b\).

This packet is source-only and uses no new numerical or Lean run.
