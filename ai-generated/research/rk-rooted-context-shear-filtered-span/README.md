# A filtered-span criterion for stage-shear preservation at arbitrary order

Keep the equal-clock stage shear of the
[rooted-context criterion](../rk-rooted-context-shear-visibility/README.md).
Work over a commutative ring. The two stages agree on the original
Butcher weight vectors through grade \(k\), where grade is rooted
size minus one. The shear has coefficients \(\alpha,\beta\), with
\(\alpha+\beta=1\) and \(\beta\) a unit. Write \(E_g\) for the
original span through grade \(g\), and put
\[
 D\coloneqq 2k+2,\qquad \boldsymbol{\xi}\coloneqq\alpha\mathbf{e}_j.
 \tag{1}
\]
As before, one-slot contexts use ordinary extensions and rooted
sums in the original tableau, and their cost is the grade they add.

**Theorem.** Suppose \(\boldsymbol{\xi}\in E_D\). If
\(\mathbf{b}^T\) annihilates every original context of cost at most
\(r\) applied to \(\boldsymbol{\xi}\), the shear preserves all
elementary weights through order \(D+r+1\), for every \(r\ge0\).
If \(\boldsymbol{\xi}\in E_{D-1}\), the original and transformed
stage-vector spans coincide at every grade after transporting the
transformed vectors back to the original coordinates. The latter
claim does not require any output annihilation.

## Proof

Use the original coordinates for both sets of vectors. Extension
applies \(A\), and transformed rooted sum uses
\[
  \mathbf{u}\star\mathbf{v}
   =\mathbf{u}\odot\mathbf{v}
      -(u_i-u_j)(v_i-v_j)\boldsymbol{\xi}.
\]
Let \(J_m\) be the span of all original contexts of cost at most
\(m\) applied to \(\boldsymbol{\xi}\), with \(J_m=0\) for \(m<0\).
We prove simultaneously that a transformed stage vector of grade
\(g\) belongs to \(E_g\), and that its difference from the original
vector belongs to \(J_{g-D}\).

Both statements hold for a leaf. Extension raises each budget by
one. For a rooted sum, take old factors \(\mathbf{u},\mathbf{v}\)
of grades \(a,b\) and their transformed factors
\(\widetilde{\mathbf{u}},\widetilde{\mathbf{v}}\). The ordinary
product part of the difference is
\[
  (\widetilde{\mathbf{u}}-\mathbf{u})\odot\widetilde{\mathbf{v}}
     +\mathbf{u}\odot(\widetilde{\mathbf{v}}-\mathbf{v}).
\]
Multiplying a vector in \(J_m\) by any vector in \(E_b\) puts it in
\(J_{m+b}\): expand the second vector in ordinary trees and take
their rooted sums with each old context. Thus the two displayed
terms lie in \(J_{a+b-D}\), even if both factors changed. The
additional shear term is a multiple of \(\boldsymbol{\xi}\).
If \(a+b<D\), one factor has grade at most \(k\) and unchanged equal
reads by induction, so this term is zero. Otherwise it belongs
both to \(J_{a+b-D}\) and to \(E_{a+b}\). The ordinary product
belongs to \(E_{a+b}\) because each transformed factor lies in the
corresponding original span. Omit rooted sums with a leaf; all
nontrivial factors then have smaller grade. This proves the induction.
Applying the output row gives the first claim.

Under \(\boldsymbol{\xi}\in E_{D-1}\), every original context of
cost at most \(g-D\) sends it into \(E_{g-1}\), by the same grade
accounting. For each original vector of grade \(g\), subtract the
difference from its transformed vector. The difference is already
in the transformed grade-\((g-1)\) span by induction; hence the
transformed span contains every original vector at grade \(g\).
The simultaneous induction gives the other inclusion.

## A seven-stage example past the earlier cutoff

Let \(A\) have first three rows \(0,\mathbf{e}_1^T,\mathbf{e}_2^T\)
and last four rows \(a\mathbf{e}_1^T+\mathbf{e}_3^T\), in order
\(a=1,2,3,4\). The output row is
\(\mathbf{b}^T=(1,0,0,-1,3,-3,1)\); mix row 3 toward row 2 with
\(\alpha=\beta=1/2\). The rows first separate at grade two on
\(A\mathbf{c}\), so \(D=4\). Since
\(\mathbf{e}_3=A\mathbf{c}-A^2\mathbf{c}\), the correction lies in
\(E_3\).

Every context of cost at most three gives zero output. No extension
leaves support at row 3 with output weight zero, and two extensions
give zero because its four recipients are terminal. With one
extension, stage factors beforehand act by scalars; those afterwards
have total grade at most two. On the four terminal rows,
\(\mathbf{c}\) takes the values \(2,3,4,5\) and \(A\mathbf{c}\)
is constant. The side products are thus polynomials in the abscissa
of degree at most two, which the four signed weights annihilate.
But the cost-four read \(\mathbf{b}^T\! C^3 A\mathbf{e}_3=6\).
The rational replay checks all 200 rooted trees through order
eight and the 286 order-nine trees. Precisely one order-nine
elementary weight changes, by \(-3\). This is an elementary-weight
comparison, not a tableau of classical order eight.

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u expected.txt -
~~~
