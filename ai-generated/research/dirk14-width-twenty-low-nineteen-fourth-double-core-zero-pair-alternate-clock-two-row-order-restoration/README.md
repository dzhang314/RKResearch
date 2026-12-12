# A two-row adjoint repair restores full order after the zero-pair fold

**Scoped reduction.** Let a real ordinary lower triangular twenty-stage
Runge–Kutta method have order fourteen, the genuine ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
               =(12,14,15,16,18,19,20),\qquad f_5=3 ,
\]
and maximal clock-invariant \(\dim U=3\) in \(M_4\), with
one-dimensional reflected-zero \(U_0\) on exactly two physical
raws. Suppose the original literal terminal clock is not one.
Grade is rooted size minus one and \(M_j=\operatorname{Ann}E_{13-j}\).
There is a real twenty-stage full order-fourteen tableau with
the same ranks through \(E_{10}\), true \(f_5=3\), full \(E_{12}\),
and a weighted literal \(c=1\) terminal axis in \(E_7\), whose
actual maximal invariant part of \(M_4\) has rank three and
only proper reflected clocks. Its true \(E_{11}\) can only be
rank nineteen or twenty. The rank-nineteen alternative is
already excluded at that actual marked endpoint, so a surviving
repair would have full \(E_{11}\). This proof does not rule out
that e11-full endpoint or claim a new unrestricted stage bound.

## 1. Exact original source and causal plain fold

Work in original forward coordinates \(C=\operatorname{diag}(c)\),
\(Y=I-C\). The [actual first-zero pair preparation](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-same-clock-anchor-complete/README.md)
before its additional anchor premise gives \(o<p\) forward,
\(m=e_o+e_p\in E_7\), the actual mass \(B=b_o+b_p\ne0\),
and the causal grade-four pure update \(A_0=A-(Am)\eta^{\mathsf T}\)
killing \(A_0m\). It preserves full order, clocks, weights,
all actual ranks and the pair agreement through \(E_9\).
In particular \(A_0\) keeps original \(D_1=0\) and \(D_2\):
the changes of their transposed columns are multiples of
\(\eta\) with coefficients \(b^{\mathsf T}Am\) and
\(b^{\mathsf T}YAm\), zero since \(Am\in F_6\).

Let \(s\) be the original literal last raw and \(\sigma=1-c_s\ne0\).
Its \(b_s\ne0\) is genuinely forced by the
[width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md),
since a trailing zero-weight row could literally be deleted.
The exact \(D_1=0\) gives \((A_0)_{ss}=\sigma\) by triangularity.
Consequently the genuine original \(D_2\in M_2\) satisfies
\[
  (D_2)_s=\tfrac12 b_s\sigma^2\ne0 .
\]
For any nonzero generator \(q\) of \(M_2\) write \(D_2=dq\).
Here \(q_s\ne0\) and \(d=b_s\sigma^2/(2q_s)\ne0\); or one
can normalize \(q=D_2\), \(d=1\). No denominator involving a
presumed nonzero second support weight is needed. Both pair
members have clock one, so \(s>p\) forward.

Use the actual first forward row \(\ell_0<p\) as an alternate
anchor, of clock \(c_{\ell_0}=0\). For \(\theta=b_p/B\) make
the invertible linear change, with other coordinates unchanged,
\[
       y_o=(1-\theta)x_o+\theta x_p,\qquad
       y_p=x_p-x_o+x_{\ell_0}.
\tag{1}
\]
Its inverse on the pair is
\(x_o=y_o-\theta(y_p-y_{\ell_0}),\
 x_p=y_o+(1-\theta)(y_p-y_{\ell_0})\).
Move the \(y_o\) row to literal terminal and include this
simultaneous permutation in the notation \(S\).
Then \(\bar A=SA_0S^{-1}\) is genuinely lower triangular:
\(Sm=e_o\) at its new terminal position, so that column
vanishes; before \(p\) old rows read no \(x_p\), and \(A_0m=0\)
then implies they read no \(x_o\). The new synthetic \(p\)-row
uses no old row after \(p\); later rows can read the now
earlier contrast. The original terminal \(s\) is now the
last row before the appended weighted terminal.

The new weights \(\bar b=S^{-\mathsf T}b\) are \(B\) at
\(y_o\), zero at \(y_p\), and unchanged elsewhere.
The new clock at \(y_o\) is one and at \(y_p\) is zero.
For every scalar polynomial \(P\), \(SP(c)=P(\bar c)\)
by the common old pair clock. Moreover with
\(\bar Y=\operatorname{diag}(1-\bar c)\), for \(k\ge0\)
\[
                        \bar b^{\mathsf T}\bar Y^k
                               = b^{\mathsf T}Y^k S^{-1}.
\tag{2}
\]
For \(k=0\) this is the weight transformation itself.
For \(k>0\) the old pair clock-one entries vanish on the
right; on the left the new \(o\) has reflected clock zero
and new \(p\) zero weight, and all other contributions
are unchanged. Therefore
\[
    \bar D_1=0,\qquad \bar D_2=d\lambda,\qquad
    \lambda=S^{-\mathsf T}q,\qquad
    \lambda_o=q^{\mathsf T}m=0,\quad \lambda_s=q_s\ne0 .
\tag{3}
\]
The zero terminal coefficient also follows directly from
\(m\in E_7\subset E_{11}\).

## 2. The exact two-row correction and the last rooted grades

Define \(z\) to vanish off the two actual rows \(s,o\)
of the transformed array, with
\[
                   z_s=-\frac{d}{b_s\sigma},
                   \qquad z_o=\frac{d}{B\sigma}.
\]
Then \(\bar b^{\mathsf T}z=0\) and
\(\bar b^{\mathsf T}\bar Y z=-d\).
The correction
\[
                         A_\sharp=\bar A+z\lambda^{\mathsf T}
\tag{4}
\]
is lower triangular: \(\lambda_o=0\), so its entire source
is supported through original \(s\), now the penultimate row.
It preserves the unit clock since \(\lambda^{\mathsf T}1=0\).
Its actual last column remains zero. Equations (2)–(3)
and the two exact correction moments give
\(D_{1,\sharp}=D_{2,\sharp}=0\) with the same \(\bar b,\bar C\).
This use of \(q\) is as the original transferred functional,
not as a claim that it belongs to the repaired \(M_2\).

For a rooted stage profile of grade \(j\), take as its ideal
new vector \(S\Phi\), where \(\Phi\) is the actual original
\(A_0\)-profile. Compare actual \(A_\sharp\)-tree vectors
to these ideals by the ordinary unary/product recursion.
A direct product comparison of ideals through grade
thirteen can differ only at the synthetic \(p\)-row.
Indeed outside the transformed pair coordinates all
evaluations are unchanged. At the weighted average row
at most one factor can differ between the old pair
members, since any differing factor has grade at least
ten. The physical weighted average is exactly
multiplicative in that situation. At \(p\) all products
with the pair factors equal intertwine, because the old
contrasts cancel and the new row then evaluates exactly
at the anchor. A product with at most grade ten
has no nontrivial differing factor (a grade-zero unit
is harmless). Thus direct product covariance is
exact through ten; any later direct error is a multiple
of \(e_p\).

For a unary advance the difference from the ideal is
\[
      A_\sharp(\text{earlier error})
                    +z\lambda^{\mathsf T}S\Phi .
\tag{5}
\]
The extra term in (5) is zero for an ideal input of grade
at most eleven, since \(\lambda^{\mathsf T}S\Phi=q^{\mathsf T}\Phi=0\).
For an ideal input of grade twelve its weighted output
is zero by \(\bar b^{\mathsf T}z=0\).
Thus all profiles through ten covary exactly, and at
grade eleven every error is a multiple of \(e_p\)
(the nontrivial direct product is a grade-ten contrast
times the clock). At grade twelve product errors, including
a possible earlier grade-eleven error multiplied by a
complementary factor, remain supported on \(p\).
Unary errors are multiples of \(H=A_\sharp e_p\) by (5).
Every grade-twelve error is therefore in
\(\operatorname{span}(e_p,H)\).

The actual zero synthetic weight and the two exact
adjoint defects give all needed output cancellations:
\[
 \begin{split}
 \bar b^{\mathsf T}e_p&=0,\qquad
 \bar b^{\mathsf T}H=\bar b^{\mathsf T}\bar Y e_p=0,\\
 \bar b^{\mathsf T}A_\sharp H
     &=\bar b^{\mathsf T}\bar Y H
       =\tfrac12\bar b^{\mathsf T}\bar Y^2 e_p=0,\\
 \bar b^{\mathsf T}\bar C H&=
          \bar b^{\mathsf T}H-\bar b^{\mathsf T}\bar Y H=0 .
 \end{split}
\tag{6}
\]
At grade thirteen a new direct error or multiplication
of a prior \(e_p\)-error by any other factor still has
zero weight. A prior grade-twelve \(H\)-term in a
nonunary product can have only a grade-one positive
complement, the unchanged actual clock, or a
grade-zero unit. Those weighted products vanish
by (6). No product can contain two previous
errors (each costs at least grade eleven).
Finally a grade-thirteen unary advance of
a prior grade-twelve error is paid by (6) and
its extra ideal term by (5). This checks every
rooted output, including the last nonunary and
second-unary uses, against the unchanged exact
original weights of the ideal profiles. Full real
order fourteen is restored.

## 3. What the repaired rank data do and do not give

All genuine \(E_j,F_j\) through ten covary exactly,
including the original scalar residual models
by (1), and the actual new terminal unit is in
\(E_7\) since \(Sm=e_o\). The terminal weight is
\(B\ne0\) at clock one. The transported \(S^{-\mathsf T}U\)
is a true invariant rank-three subspace of the new
\(M_4\): all original proper blocks are unchanged
since their covectors have zero pair entries;
\(e_p-e_o\) becomes \(e_p-e_{\ell_0}\) at their
common forward clock zero. Thus every transported
core clock is proper reflected. Maximality holds
since the new true rank-four \(M_4\) is noninvariant
by the [original outgoing two-detector argument](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#1-pay-the-actual-quotient-bands),
whose \(M_4,M_5\) ranks depend only on actual \(e_9,e_8\)
and whose scalar budget is valid on the repaired method.
The
[full-twelfth theorem](../dirk14-width-twenty-deficient-twelfth-complete/README.md)
gives true \(e_{12}=20\), and the
[true ordinary strict-growth ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives)
gives \(19\le e_{11}\le20\) from actual \(e_{10}=18\).
For \(e_{11}=19\) the
[verified exact marked fifth-three endpoint](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-three-complete/README.md)
applies unchanged and excludes the repair. No
assertion that this endpoint currently covers rank
twenty at \(E_{11}\) is needed for this reduction.

In particular, when \(U_0\) is tilted and \(q_p\ne0\), the
old \(q\) must not be presumed a repaired \(M_2\)
generator. The actual grade-ten pair contrast is
nonzero on some true rooted profile since
\(U_0\not\subset M_3\). Its product with the grade-one
clock gives a grade-eleven synthetic error with nonzero
coefficient, since \(c_{\ell_0}-1=-1\). Also
\(\lambda_p=q^{\mathsf T}S^{-1}e_p=q_p\), by
\(q^{\mathsf T}m=0\). Thus \(\lambda\) really can
read that grade-eleven error even though it kills the
ideal old vector. This is the exact reason to regard
(4) as an order repair, not an automatic recovery of
the old grade-eleven annihilator.
