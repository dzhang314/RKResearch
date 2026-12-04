# A real second-Beta-through-ten inlet, and its next active-support barrier

Continue the
[two-exception real release with nonunit row sixteen](../erk12-seventeen-two-exception-nonunit-beta)
at \(x_{16}=7/10\). There is now a strict **seventeen physical row**
tableau with actual weight row \(q_2\) true for second Beta on all
**1,205 rooted trees through size ten**. Its new clock is 1, with
nonzero ordinary-Beta coefficient
\(-1.21077451309151\ldots\). This is a necessary partial inlet for a
nineteen-stage order-twelve tableau, not an ordinary order-twelve
method.

For these fixed seventeen rows there is nevertheless no first-Beta
through eleven on width eighteen **with weights supported only on
the previously active sites and the new stage**. In particular the
five old rough output weights are kept zero in this scoped exclusion.
The proof does not assume the new eighteenth primal row is honest
or that its primitive defect has any particular form. No unrestricted
bound changes.

## 1. Exact coherent strict extension

Use the previous true third-Beta row \(q_3\) through nine on sixteen.
None of its active clocks is at 1. Define the ordinary coordinates of
the new second-Beta weight by
\[
            q_{2,i}=\frac{3q_{3,i}}{1-c_i},\qquad
            q_{2,*}=\ell_2(1)-\sum_{\mathrm{old}} q_{2,i}.
\]
The row appended to the strict matrix is
\((q_3-q_{2,\mathrm{old}}A_{16})/q_{2,*}\), with a rigorously nonzero
denominator. It has clock 1 and satisfies, on all physical entries,
\[
                q_2 A_{17}=q_3,\qquad q_2(I-C)=3q_3 .
\]
These identities are precisely the
[guarded unit extension](../erk12-seventeen-release-graded-beta-chain).
For completeness, every nonunary tree through ten has a child of
size at most four. Its honest state can be replaced by the
corresponding number of genuine leaves. Removing a leaf then uses
the lower real \(q_2,q_3\) reads and the leaf identity; the actual
unaries are already paid by the first row identity. This proves the
rooted assertion by equality. The normalized and independently
enumerated unscaled recursions both check all 1,205 inputs on the
same exact real branch.

## 2. Two actual independent deficits before the fifteenth stage

Use the prior notation: \(R\) is the degree-six polynomial on the
unchanged active base, \(H=G+\Delta\), the three exceptional active
clocks on width fourteen are \(t,u,x\), and \(\Delta_u=s\ne0\).
The physical lower moment space considered here is the column of
scalar degrees 0 through 7 and \(H,CH,C^2H\). For each \(\ell_m\) the
target is the exact continuous scalar moments and three zero marks.
An actual Beta row through size eight necessarily satisfies these
conditions, using the ordinary bushes and actual size-five-child
marked roots. They are necessary, not sufficient for size eight.

Eliminate the three exceptional H weights by those three mark
equations and the ordinary six base weights by scalar degrees
0 through 5. The remaining two independent reads are precisely
the scalar targets on \(R,XR\). For \(m=2,3\), the exceptional marks
at t,x have zero mass product, and the remaining one at u has
product \(-\ell_m G\), by
\(\ell_m((X-u)G)=\ell_m(X(X-u)G)=0\). Hence their two missing read
vectors on width fourteen are
\[
 \left(\ell_m R+\frac{R(u)}s\ell_m G,\
       \ell_m(XR)+\frac{uR(u)}s\ell_m G\right),\qquad m=2,3 .
\]
Their determinant is separated from zero in the exact real seed
enclosure. Thus the ideal second- and third-Beta moment columns
are independent modulo the actual width-fourteen coordinate rows.

At width fifteen the additional physical row can add at most one
direction to that quotient. It adds the third-Beta direction since
the true third-Beta reference through eight already exists there.
The fourth-Beta target is also available there. The \(\ell_2\)
moment target is therefore impossible on the **active width
fifteen** support.

At width sixteen the third Beta through nine is true. Apply
\(q_3(C-yI)\) with \(y=c_{15}\) to the same moment constraints.
The continuous target is \((1-y)\ell_3-4\ell_4\), already in
the width-fifteen image. The coefficient on the physical
sixteenth coordinate is \((c_{16}-y)q_{3,16}\ne0\). Hence
the sixteenth moment column itself lies in the width-fifteen
image. In particular \(\ell_2\) is still absent on the **active
width-sixteen** support. This conclusion keeps the true
individual coefficients, not just grouped abscissae.

## 3. The first-Beta obstruction on this fixed active host

Suppose \(p\) is first Beta through eleven on an otherwise arbitrary
eighteenth extension and its five old rough output entries are zero.
Write its new clock \(w\).

* If \(w=1\), \(p(I-C)\) has both seventeenth and eighteenth
  entries zero, and buys \(2\ell_2\) through ten by the true leaf
  operation. It would therefore give the missing second-Beta
  scalar/mark target of §2 on the active width-sixteen support.
* If \(w\ne1\), define the old support reference
  \(r=[p(C-wI)+2q_2]/(1-w)\). It has no eighteenth component and
  is true for \(\ell_1\) through ten, again by actual root-leaf
  addition. Multiply its row by \((I-C)(C-c_{16}I)\).
  The physical seventeenth and sixteenth components vanish.
  Through size eight this row then pays
  \(2(1-c_{16})\ell_2-6\ell_3\) by the two actual leaf operations.
  Since \(c_{16}=7/10\ne1\) and \(\ell_3\) is available on active
  width fifteen, this again realizes the missing \(\ell_2\)
  moment target there.

Thus this particular second-Beta inlet cannot be continued under
the stated active support. An earlier release or actually active
old rough weight is a different case. In particular we have not
used the order-eleven condition involving two size-five children;
the support contradiction precedes that additional nonlinear test.

## Replay

Use Python 3 and python-flint. Set RK_RESEARCH_DIR to the published
research directory. The replay pins the earlier two-exception packet,
reconstructs its original root and scalar/adjoint rows, checks the
new strict row and degree-ten payouts by two distinct literal
enumerations, and checks the signed two-column determinant.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
