# A tilted two-raw zero core has a guarded alternate-clock correction

**Scoped theorem.** Let an original real ordinary lower triangular
twenty-stage order-fourteen Runge–Kutta tableau have genuine
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), a
three-dimensional maximal clock-invariant \(U\subset M_4\),
and a one-dimensional reflected-zero part \(U_0\) supported
on exactly two original raws. Grade is rooted size minus one,
\(M_j=\operatorname{Ann}E_{13-j}\). Write \(o<p\) in forward
order for the pair, and let \(q\ne0\) generate the actual
\(M_2\). Either of the following exact guards suffices
for exclusion, at either fifth pure rank:
* \(q_p=0\);
* there is a separate physical row \(r>p\) in forward order
  with \(b_r=0,\ q_r\ne0\), and a separate earlier forward
  anchor \(\ell<p\) with \(c_\ell\ne c_r,\ c_\ell\ne1\).

The guard does not assert that such an unweighted receiver
exists. No \(U_0\subset M_3\), same-clock anchor, or literal
terminal-clock assumption is used. If the anchor has the
same clock one, use the separate
[same-clock pair theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-same-clock-anchor-complete/README.md)
instead. Wider support, both guards failing, and the
unrestricted stage interval remain separate.

## 1. Original pair ingress and exact weighted coordinates

The [first-retained-zero cut](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-first-retained-cut/README.md)
forces a first scalar-live retained zero strictly before
the fifth and in the actual two-raw support. Causal deletion
keeps the earlier forward member \(o\) and removes \(p\).
The line is \(\mathbb R(e_p-e_o)\) since it kills the unit,
and the pair agrees through \(E_9\), not necessarily \(E_{10}\).
Its actual selector \(m=e_o+e_p\) has nonzero original
weighted mass \(\beta=b_o+b_p\). The
[marked-pair preparation](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-same-clock-anchor-complete/README.md)
gives a genuine grade-four-source pure update \(A'\),
with \(A'm=0\). This preparation uses \(E_9\) agreement
and requires no external anchor. It preserves full order,
all true spaces and \(q\), as well as all clocks and
physical weights. In particular the literal paired
\(F_6\) column used for it has zero ordinary clock moments,
so the original true \(D_1\) is unchanged:
\(b^{\mathsf T}A'=b^{\mathsf T}(I-C)\).
The actual \(D_2\) for \(A'\) is in \(\mathbb R q\)
(it need not equal a chosen generator, or be nonzero).
Both old pair clocks are one.

Use any earlier outside anchor \(\ell<p\) in the
first guard (for example the literal initial row).
In the second guard use the paid \(\ell,r\).
Set \(\theta=b_p/\beta\), and let \(S\) denote the
following physical transformation:
\[
 \begin{split}
 y_o&=(1-\theta)x_o+\theta x_p,\\
 y_p&=x_\ell+x_p-x_o,\\
 y_r&=x_r+\mu(x_p-x_o)\qquad\text{(second guard only)}.
 \end{split}
\]
All other coordinates are unchanged; in the first
guard omit the last row and take \(\mu=0\).
The inverse reinstates \(x_p-x_o=y_p-y_\ell\);
\(x_o=y_o-\theta(y_p-y_\ell)\),
\(x_p=y_o+(1-\theta)(y_p-y_\ell)\), and, if used,
\(x_r=y_r-\mu(y_p-y_\ell)\).
Then move \(y_o\) to physical forward terminal.

As \(S m=e_o\), the \(y_o\) column of \(\bar A=SA'S^{-1}\)
is zero. No old row before \(p\) reads \(y_p\): its old
row could not read \(x_p\), and hence could not read
\(x_o\) by \(A'm=0\); nor could it read \(x_r\) if
the later receiver is used. The new \(p\) row combines
rows \(\ell,o,p\). A new \(r\) row combines \(r,o,p\),
all no later than \(r\), and old receivers of \(x_r\)
cannot precede \(r\). Thus the transformed operator
is literally lower triangular. Its new weights are
\(\bar b_o=\beta\ne0,\ \bar b_p=0,\ \bar b_r=0\)
when used, and unchanged outside these rows.
Its actual clock \(\bar c=Sc\) is one at \(y_o\),
is \(c_\ell\) at \(y_p\), and keeps \(c_r\) at \(y_r\).
There is exact scalar covariance
\(S P(c)=P(\bar c)\) for every scalar polynomial:
the old equal pair gives zero contrast, and the
remaining original values are either unchanged or
taken at the actual anchor. Thus both the unit
and literal \(C(2)\) are preserved.

Moreover
\[
  \bar b^{\mathsf T}(I-\bar C)=b^{\mathsf T}(I-C)S^{-1},
  \qquad \bar b^{\mathsf T}\bar A=\bar b^{\mathsf T}(I-\bar C).
\]
These follow from zero synthetic weight, equal old pair
clocks one, and unchanged actual weighted clocks outside
the pair. They do not require an equal-clock anchor.

## 2. The grade-eleven defect and both grade-thirteen propagations

The pair has genuine \(E_9\) equality, so a rooted
factor can differ across it first at grade ten.
Let \(\delta\) denote that factor's old pair difference.
At most one factor can differ within total grade
thirteen. Pair averaging at \(y_o\) is then exact,
and direct product mismatches occur only at the
synthetic positions \(p,r\). Unary advances intertwine.
Thus all genuine profiles through grade ten covary
exactly. For a product of grade eleven, a nontrivial
complement to the first differing factor is a single
grade-one clock. Relative to the ideal transformed
profile, the only possible discrepancy is
\(\delta w\), where
\[
            w=(c_\ell-1)e_p+\mu(c_r-1)e_r
\]
and the receiver term is omitted in the first guard.
The pulled-back vector is
\[
 z_0=S^{-1}w
  =(c_\ell-1)(-\theta e_o+(1-\theta)e_p)
       +\mu(c_r-c_\ell)e_r .
\tag{1}
\]
This identity is exact in original coordinates and
does not require a same-clock or cubic-matched anchor.

The actual \(m=e_o+e_p\) lies in \(E_7\subset E_{11}\),
and \(q\in M_2=\operatorname{Ann}E_{11}\), with both
true spaces preserved by the pure update.
Thus \(q_o+q_p=q^{\mathsf T}m=0\). In the first guard \(q^{\mathsf T}z_0=0\)
from \(q_p=0\). In the second choose
\[
                 \mu=-\frac{(c_\ell-1)q_p}
                              {(c_r-c_\ell)q_r}.
\]
Both denominator factors are paid. Again \(q^{\mathsf T}z_0=0\).

For every synthetic coordinate \(i=p,r\) in use,
\(S^{-1}e_i\) is supported on the old pair and, possibly,
the old unweighted receiver \(r\).
Thus \(\bar b^{\mathsf T}e_i=0\) and
\(\bar b^{\mathsf T}\bar A e_i=b^{\mathsf T}A'S^{-1}e_i=0\)
by the original \(D_1=0\) and the old pair clocks one.
This covers both a grade-twelve direct product error
and a grade-eleven mismatch multiplied by a low scalar
complement, even if either then feeds a unary advance.
For the second propagation of the first mismatch, (1)
gives
\[
 \bar b^{\mathsf T}\bar A^2 w=b^{\mathsf T}A'^2 z_0
   = D_2^{\mathsf T}z_0+\tfrac12 b^{\mathsf T}(I-C)^2 z_0=0 .
\]
The first term vanishes because the genuine \(D_2\) is
a multiple of \(q\); the second because of the same
pullback support and old zero receiver weight.
Using the already checked transformed \(D_1\),
\(\bar b^{\mathsf T}\bar C\bar A w
 =\bar b^{\mathsf T}\bar A w-\bar b^{\mathsf T}\bar A^2 w=0\).
Thus unary-times-clock is checked independently of the
second unary case.

For completeness through grade twelve nonunary errors
remain in the synthetic axes: earlier grade-eleven
factor errors are supported there, and so is any new
direct product mismatch. A unary of grade eleven
can only add \(\bar A w\) at grade twelve.
Through grade thirteen, products of grade-eleven
errors with a low complement still lie on the
synthetic axes; a grade-twelve unary error in a
positive-factor product can be multiplied only by the
grade-one actual clock, giving \(\bar C\bar A w\).
A final unary gives only the single advances of the
synthetic axes and the second advance \(\bar A^2w\).
Two changed factors cannot occur within these grades.
Thus the stated cancellations cover every grade
through thirteen. As the transformed output functional
agrees exactly with the original on ideal transformed
vectors, the new physical tableau has full order fourteen.

## 3. Recover the exact ingress before the marked contradiction

Covariance through grade ten keeps \(e_6,\ldots,e_{10}\)
and \(f_5\) exactly. The transformed \(S^{-\mathsf T}q\ne0\)
annihilates grade eleven as well: it annihilates the
ideal transformed vectors, and their only possible
grade-eleven corrections are multiples of \(w\) with
\(q^{\mathsf T}S^{-1}w=0\).
Thus \(18=e_{10}\le\bar e_{11}\le19\).
The [global exclusion of deficient \(E_{12}\)](../dirk14-width-twenty-deficient-twelfth-complete/README.md)
gives full \(E_{12}\). If \(\bar e_{11}=18\), the
already complete [real rank \((12,14,18)\) exclusion](../dirk14-width-twenty-full-twelfth-low-eighteen-local-fifth-three/README.md)
(the cyclic and both local fifth cases cited there)
contradicts the actual transformed method. Hence
\(\bar e_{11}=19\). This rank recovery uses no target
marked-chart exclusion.

The transformed \(S^{-\mathsf T}U\subset\bar M_4\)
is clock invariant and three-dimensional. Indeed its
old local line \(e_p-e_o\) goes to \(e_p-e_\ell\)
at the common new clock \(c_\ell\).
Every old proper block is unchanged except that an
old coefficient at \(r\) can add a multiple of this
transformed local difference. Subtracting the latter
recovers the same proper blocks at their unchanged
clocks. The genuine real \(M_4\) noninvariance test
from the paired ingress therefore gives maximal rank
exactly three. Exact \(E_7\) covariance sends \(m\)
to the true original \(y_o\) axis, now literal terminal
clock one with nonzero physical weight.
The separate [marked fifth-three](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-three-complete/README.md)
or [marked fifth-four](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-four-complete/README.md)
endpoint gives the contradiction with the unchanged
fifth pure rank.

This is a written result with its explicit receiver
guard; no numerical or Lean verification is added.
