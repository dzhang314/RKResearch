# A latest true contrast must read three missing divided-tap pools

In the
[all-paid divided-tail chart](../erk16-width25-seven-seeds-divided-tail-support/README.md)
for original width-25 explicit ordinary order sixteen,
assume \(f_7=7,f_8=10\), seven reflected seed labels,
blind rank four, six true contrast labels, nine signed
nonzero \(yb\)-pools, true physical contrast origin and
an actual quartic \(Q\). Over characteristic zero or
\(103\), at its latest true contrast every one of the
three missing seed labels has a **nonzero actual
divided-contrast tap pool** from later stages.
In particular the two-late-missing-label case of the
original tail-support proof is impossible, and the
latest true contrast is at most physical stage 21
(including the later terminal in the count).
No full mixed-pencil exclusion is asserted.

## 1. The scalar input is earned from actual pooled taps

Use the same common division
\(Q=M_3(Y)(Y-\xi),\ P=\kappa M_3(Y)\),
and \(L=yb(y-\xi)-\kappa d\), from that proof.
At the last original true contrast index \(i\)
write \(a=y_i\) and define the signed divided
tap pool at each missing numerical label \(\alpha\)
to be
\[
                 \sum_{j>i,\;y_j=\alpha} A_{ji} L_j .
\]
All other divided sources are zero in this
strict reverse read: the other true contrasts
are earlier and no other later support was added
by division. Masking only the labels whose displayed
**tap pools** are nonzero therefore kills the actual
read, even when other later physical \(L_j\)'s do
not vanish separately. With at most one nonzero
tap pool the same \(Y\)-weighted moments and
Cauchy Gram as in the support proof contradict
the nonzero resulting fit.

Suppose exactly two tap pools are nonzero.
The three actual unmasked cubic moments imply that
the associated two missing roots and \(\xi\) are
\(a\) times the three distinct roots of
\[
                     C(X)=35X^3-60X^2+30X-4 .
\]
Call those two normalized missing roots \(s_1,s_2\),
and the third **actual missing** label \(\gamma\).
It need not equal the extra polynomial root \(\xi\).
The quartic is proportional to
\(C(Y/a)(Y-\gamma)\).
This conclusion only uses the tap pools at the
last mark; it does not assume any missing label
has a particular physical placement relative
to the prior mark.

Let \(b\) be the actual previous true contrast.
Put \(r=b/a\), nonzero and different from one.
The original prior \(Y-a\)-masked port on the
whole true \(Q\) gives
\[
 \gamma L_0(r)=a L_1(r),\qquad
 L_0(r)=(5r-2)(7r-6),\qquad
 L_1(r)=r(30r^2-35r+8).
\]
Indeed the primitive polynomials on \(C\)
against \(X(X-1)\) and \(X^2(X-1)\) have common
factor \(r^2(r-1)^2/6\), which is stripped before
specialization. The replay checks these identities
over \(\mathbb Q\).

The monic degree-eight hull \(F\) after removing the
origin is in \((A,B,YB)\), with \(A=J_6,B=J_7\)
for weight \(Y(1-Y)\). It contains the three reserved
roots \(a,as_1,as_2\) and both \(b,\gamma\).
All these roles are distinct in the original chart.

## 2. Compact finite test and integral transfer

For each unordered pair \((s_1,s_2)\) among the
three \(C\)-roots, take the determinant of the
three evaluation rows on \((A,B,YB)\) at
\(a,as_1,as_2\). It must vanish at the actual
\(a\). Its degree is at most 21, and its exact
factor \(a^3\) follows before specializing:
every determinant term in the expansion has
three distinct exponents of the evaluation
variable and hence total exponent at least three.
At \(103\), the normalized determinant has
degree 18 and a unit constant on all three
geometric pair assignments. Its gcd with all
three two-by-two minors on \((A,B)\) is one.
Thus at every remaining \(a\)-root some pair
has an invertible minor on \((A,B)\), so the
actual monic pencil can be reconstructed by
two evaluations also on reduction.

The normalized \(C\) splits in a degree-two
field at \(103\). The three univariate normalized
determinants have 16 irreducible fibres over
this common field, representing all 54
geometric \(a\)-values with their given
normalized pair. Each reconstructed monic \(F\)
is squarefree and nonzero at \(0,1\).
Divide \(F(ar)\) by the three reserved factors
\((r-1)(r-s_1)(r-s_2)\) to get the true necessary
remaining-root condition for \(b/a\).
If \(F(Y)=\sum F_jY^j\), the homogeneous
prior condition also gives
\[
                 \sum_{j=0}^8 F_j
                         (aL_1(r))^j L_0(r)^{8-j}=0.
\]
This uses \(F(\gamma)=0\) and
\(\gamma L_0=aL_1\) without dividing by the
specialized \(L_0\). The gcd of this polynomial
and the divided \(F(ar)\) is one at all
16 residue fibres. This excludes
characteristic \(103\) directly.

For characteristic zero, choose an algebraic
solution of the necessary scalar equations
via the weak Nullstellensatz if one exists,
recording the original nonzero and distinct
root guards. At any place over \(103\), the
\(C\)-roots are integral and reduce to distinct
nonzero roots, different from one. The leading
and constant coefficients of the divided
\(a\)-determinant are units by the finite check
and its exact degree bound. Consequently \(a\)
is integral and remains nonzero. The verified
unit \((A,B)\)-minor makes the original monic
\(F\) integral by Cramer's rule; its root
reductions are distinct by the checked
squarefreeness. In particular \(b/a\) specializes
to a root of the divided \(F(ar)\), and the prior
homogeneous polynomial reduces too. The
finite gcd contradicts that solution.
No integrality assumption on an actual tableau
or unverified determinant guard is used.

Thus all three missing divided-tap pools are
nonzero at the latest actual contrast. Each
contains at least one actual strictly later
physical row with nonzero \(A_{ji} L_j\).
Together with the separate original terminal,
these are four distinct later rows.

Run the standalone exact polynomial and
finite extension replay with Python and python-flint:

    python3 replay.py
