# A low-order obstruction to a unit-shadow continuation

This exclusion concerns the distinct-nonunit four-transfer family
from the published rational 12-stage fourth-child prefix. All four
new clocks in this family are different from 1, the original
beta-6 and beta-7 references are taken on the same eligible
old support, and the resulting beta-3 row clears the old unit
mass. The transfers must satisfy the stated lower weighted
identities on the actual rows. No exclusion of arbitrary
17-stage or 19-stage tableaux is implied.

Write \(\ell_m(X^k)=k!/(k+m+1)!\), and let \(D\) and \(H\) be the
fourth-child defect and the size-five bush defect, respectively.
The components of \(D\) and \(H\) are, by definition, the
normalized primitives minus \(c^4\) or \(c^5\) on the support.
The weights of any beta row through order six annihilate both
of these vectors by the ordinary normalized rooted-tree conditions.

## An anchored low vector

On the old eligible support choose
\[
 f=1+\frac{65262059882}{4227330687}D
     -\frac{17725922496}{1409110229}H .
\]
Its old unit coordinate is zero. Exact rational elimination gives
\(f=(I-C)g\) on that support, with \(g=p(C)1+\rho D\) for
a polynomial \(p\) of degree at most four. The verifier computes
\(p,\rho\) from these equations and checks \(p(0)=1\).

The early beta-3, beta-4 and beta-5 references and the literal
leaf multiplication formula give
\[
  \ell_4(p)=\ell_3(1)/4,\qquad
  \ell_5(p)=\ell_4(1)/5,\qquad
  \ell_6(p)=\ell_5(1)/6.
\]
For the first identity use \(r_3(I-C)=4r_4\) on the old
prefix and apply both sides to \(g\). For the second use
\(r_4(I-C)=5r_5\) after pooling the repeated nonunit pair;
\(g\) agrees at the two copies. For the third,
\(r_5(I-C)/6\) is itself a beta-6 row through order five,
and can be applied to \(g\). The moment identities can
also be checked directly from the rational polynomial.

## Propagation through all four transfers

For a transferred beta-\(j\) row \(q_j\), write \(L_j\) for
\(\sum_{c_i\ne1} q_{j,i}f_i/(1-c_i)\), with \(f\) now
evaluated on the extended tableau. The early \(r_j\)
give \(\ell_j(p)\) when applied to the old \(f/(1-c)\);
the vanished unit coordinate can be filled with zero as
in the rational \(g\) calculation. If \(x_j\) is the appended
clock for the beta-\(j\) transfer, its defining equation gives
\[
 L_j=\ell_j(p)-\frac{j+1}{1-x_j}L_{j+1}
                  +\frac{\ell_j(1)}{1-x_j}.
\]
Indeed, divide its old-coordinate identity by
\((1-c_i)(1-x_j)\), sum against \(f_i\), and include the new
coordinate using \(c_{\rm new}=x_j\). The old unit coordinate
makes no contribution since \(f_i=0\), and \(q_j f=\ell_j(1)\)
by its actual order-six conditions. Both eligible old null
directions annihilate \(g\) by the order-five equations.

Here \(L_7=\ell_7(p)\) for the initial beta-7 row and the
unit-clearing relation is \(\prod_{j=3}^6(1-x_j)=7/99\).
With the three moment identities just proved, the recurrence
reduces to
\[
 L_3=\ell_3(p)+11880\ell_7(p)
         -\frac{120\ell_6(1)}{7/99}.
\]
On polynomials of degree at most four, the following exact
identity holds (it suffices to check the five monomials):
\[
 \ell_3+11880\ell_7 =
 \frac{\operatorname{ev}_0}{1680}+36\ell_4-540\ell_5+3960\ell_6.
\]
Substitution gives \(\ell_2(1)-3L_3=1/11760\).

## Consequence and scope

If \(W_i=3q_{3,i}/(1-c_i)\) on the nonunit coordinates,
then \(Wf=3L_3\), not the value \(\ell_2(1)\) required of a
beta-2 row through order six. No choice of weights at the
original unit changes this discrepancy. In particular this
rules out the direct shadow plan in which the beta-2 weights
on the two matching unit stages cancel and can be discarded
through order nine.

Separately, if a selected width-16 member has full rooted
profile rank through order eight, it has a unique beta-3
row through order eight. In that case any beta-2 row through
order nine on those sixteen stages has
\(r_2(I-C)/3=q_3\) by the leaf formula and uniqueness, so
its nonunit weights would have to be \(W\). It cannot
exist in this family. A proposed nonunit seventeenth-row
extension with beta-2 through order ten would project back
to that impossible beta-2 row through nine by the leaf
formula. This last conclusion uses the additional rank
hypothesis explicitly; the rational discrepancy itself
does not require it.
