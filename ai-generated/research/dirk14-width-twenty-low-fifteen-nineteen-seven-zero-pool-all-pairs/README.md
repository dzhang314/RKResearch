# Every seven-zero-pooled low-fifteen flag reduces to actual dirty pairs

**Theorem.** Consider an original real ordinary lower triangular twenty-stage order-fourteen Runge–Kutta tableau with full \(E_{12}\) and \((e_6,e_7,e_{11})=(12,15,19)\). Let \(q\ne0\) generate \(M_2=\operatorname{Ann}E_{11}\). Suppose \(q\) has exactly seven numerical support labels, with pooled \(q\) zero at each. Then an actual order-preserving lower triangular same-clock change makes the physical \(q\)-support exactly seven pairs, one pair per label. The new real tableau has the same stated ranks, the same actual clock order, and the supported-in-\(q\) subspace of its \(M_7\) has rank six. Each active pair has at most one nonzero ordinary weight. Ordinary weights on other rows are not discarded. In particular, if originally no ordinary weights lie outside the \(q\)-support, the [seven-Gauss chronology](../dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization/README.md#4-no-weighted-exterior-rows-a-fixed-causal-gauss-comparison) applies without any original supported-\(M_7\) assumption.

This is a normalization and an exhaustive reduction of the seven-label geometry, not an unrestricted exclusion of the rank tuple or a new stage bound.

## 1. All genuine fifth inputs are constant on each dirty fibre

Grades are rooted order minus one and \(M_j=\operatorname{Ann}E_{13-j}\). As in [the original rank and cyclic band argument](../dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization/README.md#1-what-the-actual-ranks-pay), before that argument's physical support premise, the actual first row is zero, \(C(2)\) holds, \(D_1=A^{\mathsf T}b-(I-C)b=0\), \(f_6=5,\ f_7=7\), \(M_6=q\mathcal P_4(C)\), and \(q\mathcal P_5(C)\subset M_7\). In either terminal case these are original low-grade spaces; \(q\) need not be an original nonzero \(D_2\) in the terminal-one case. Each dirty fibre means the actual \(q\)-active rows of one numerical label, not the whole clock if there are other rows at that value.

For a column \(z\), write \([qz]_\tau=\sum_{i\in S_\tau}q_i z_i\) on the dirty fibre \(S_\tau\). The span \(W\) of the seven physical local restrictions of \(q\) contains \(q\mathcal P_5\) and has rank seven. By the [zero-pooled localization obstruction](../dirk14-width-twenty-zero-pooled-sixth-clock-localization/README.md), \(W\) is not contained in \(M_7\). Hence \(\dim(W\cap M_7)=6\) and the map \(z\mapsto([qz]_\tau)_\tau\) on true \(E_6\) has rank one, the barycentric line \(\mathbb R\mu\) annihilating \(\mathcal P_5\) on these seven labels. Every entry of \(\mu\) is nonzero. Choose \(w\in F_6\) with profile \(\mu\), since scalar polynomial evaluations contribute no profile.

Both \(F_5\) and \(CF_5\) are in \(F_6\). Their profiles could not contain a nonzero vector \(\mu\) and its clock multiple in a single line on seven distinct labels. Thus \(F_5\) has zero profile. If \(f_5=4\), the true one-step advance is \(F_6=F_5+CF_5\) by the outgoing two-detector test, a contradiction. Consequently \(f_5=3,f_4=2\), and \(F_5=F_4+CF_4\) by the same outgoing test. These one-step arguments project along a supposedly invariant lower pure space and then use \(x(x-a)(x-t)\mathcal P_1\) at the first two retained proper scalar detections; the true compensated rank is at most one, whereas two independent primitive values are required. The true \(F_5\) is itself noninvariant by the incoming one-cut argument in the same prior §1. Hence
\[
                         E_6=E_5+CE_5+\mathbb Rw .
\tag{1}
\]

For \(f\in E_4\), the genuine \(4+7=11\) product gives \(q\odot f\in M_6=q\mathcal P_4\). Thus its dirty trace is scalar polynomial of degree at most four, pointwise. The true advancement for \(F_5\) gives \(E_5|_{\cup S_\tau}=\mathcal P_5(c)|_{\cup S_\tau}\). In particular all \(E_5\) vectors are constant on each dirty fibre, and true \(E_6\) variations there are a common multiple of those of \(w\) by (1).

Every true \(E_7\) profile lies in the annihilator of \(\mathcal P_4\) by \(M_6=q\mathcal P_4\), and \(w,Cw\) realize a basis. Thus for any \(y\in E_7\) there is an affine polynomial \(P\) such that \(y=wP(c)+z\) with \([qz]_\tau=0\) for all fibres. Write
\[
                         b\odot w=qT(c),\qquad \deg T\le4 ,
\tag{2}
\]
by the true \(bF_6\subset M_6\). This is pointwise, including at all exterior rows. In particular \(\sum_{i\in S_\tau}b_iw_i=0\), and \(\sum_{i\in S_\tau}b_i w_i z_i=0\) whenever \([qz]_\tau=0\).

## 2. Why the lower triangular changes preserve the actual order

All row operations below are within same-clock subsets of the current dirty rows. Their combined real matrix \(S\) is row-stochastic, invertible and lower triangular in the original order. Set
\[
 A'=SAS^{-1},\qquad b'=S^{-\mathsf T}b,\qquad
 q'=S^{-\mathsf T}q,\qquad w'=Sw .
\]
This preserves the actual clocks and \(D_1'=0\), since \(SC=CS\) and \(S\mathbf1=\mathbf1\). The literal first zero row stays zero. The numerical pools of \(q\) and \(q\odot w\) are unchanged, fibre by fibre, by dual transformation. In particular each label keeps the nonzero profile \(\mu_\tau\). No higher-rank statement below substitutes a pooled vector for a physical covector.

For actual columns \(x,y\), write their product defect
\[
             \delta(x,y)=(Sx)\odot(Sy)-S(x\odot y).
\]
Any such defect is zero if one factor is constant on all subsets mixed by \(S\), by row stochasticity. Since all \(E_5\) vectors are constant on the dirty fibres, exact rooted covariance holds through grade eleven. Thus, once order is verified, the quoted spaces and ranks through eleven transform exactly. At grade twelve the only new defect is a scalar multiple of \(\delta(w,w)\); at grade thirteen the new products are scalar combinations of \(\delta(w,w),C\delta(w,w),\delta(w,z)\) for actual \(z\in E_7\) with zero \(q\)-profile. This follows from (1) and the affine description of \(E_7\) profiles. The only inherited grade-twelve terms can multiply the clock or advance by \(A'\). By \(b'^{\mathsf T}A'=b'^{\mathsf T}(I-C)\), they are killed when \(\delta(w,w)\) and \(C\delta(w,w)\) are killed. A previous grade-twelve discrepancy cannot combine with another noncovariant product through grade thirteen. This inductive list uses the actual rooted extension and rooted sum, and includes iterated multi-factor products.

In particular each of the following operations is safe:

* A mix within a subset on which \(w\) is constant. Every relevant grade-six factor is constant on the subset, so no weight discrepancy occurs through grade thirteen.
* A mix only among zero ordinary-weight rows. Such rows still have zero ordinary weights after the change. All new product defects are on those rows. The advanced grade-twelve term is killed as above.
* A same-clock change for which \(b'\odot w'=S^{-\mathsf T}(b\odot w)\) pointwise holds. Then \(b'^{\mathsf T}\delta(w,z)=0\) for every \(z\), including \(z=w,Cw\), by duality. This stronger local condition will be used for one cancelling triple.

These checks preserve every elementary weight through order fourteen. They are not mere formal agreement through order twelve and do not assume exact pointwise covariance at grades twelve and thirteen.

## 3. Remove the hard cancelling fibres

Let \(B_\tau\) be the sum of the ordinary weights on the current \(q\)-active rows at \(\tau\); existing \(q\)-clean ordinary weights at that same clock are not part of this sum. First treat \(B_\tau=0\) with some nonzero ordinary weights and \(T(\tau)\ne0\). In this active fibre all \(b_i,w_i,q_i\) are nonzero by (2). There must be at least three distinct \(w_i\): if there were at most two, the equations \(\sum b_i=\sum b_i w_i=0\) would force \(\sum b_i w_i^2=0\), contradicting \(T(\tau)\mu_\tau\ne0\).

Suppose actual indices \(i<j<k\) have three distinct head values \(a=w_i,\ u=w_j,\ v=w_k\) and
\[
                 D=(v-a)+(q_j/q_k)(u-a)\ne0.
\]
On these three rows take the lower triangular row-stochastic block
\[
 S_{ijk}=
 \begin{pmatrix}
 1&0&0\\
 1-t&t&0\\
 1-\ell-m&\ell&m
 \end{pmatrix},\qquad
 t=\frac{a}{a-u},\qquad m=\frac{v-a}{D},\qquad \ell=m\frac{q_j}{q_k}.
\tag{3}
\]
Both pivots are nonzero. Directly \(w'_i=a,w'_j=0,w'_k=v\); and dual transformation gives \(q'_j=0,\ q'_k=q_k/m\). At the middle row,
\[
                       b'_j=\frac{b_j(1-u/v)}{t}\ne0.
\tag{4}
\]
On rows \(j,k\) we have \(b' w'=T(\tau)q'\) pointwise. On row \(i\) the same equality follows by conservation of the sum of \(b w\) on the sub-block and the sum of \(q\) on it. The other rows are unchanged. Thus (3) satisfies the third safe criterion in §2, preserves actual order, and replaces the middle raw by a genuine weighted exterior row with head zero. The sum of the ordinary weights on the remaining active rows is now nonzero: the whole former active sum is unchanged and the only vanished \(q\)-entries in this changed sub-block are \(q'_j\) and possibly \(q'_i\); if \(q'_i=0\), \(w'_i=a\ne0\) forces its ordinary weight zero by (2). Hence the new active sum is exactly \(-b'_j\).

If no actual three-distinct chronological triple has a nonzero \(D\), start with the earliest active head value \(a\). There cannot be three different later values other than \(a\): for any two such later indices the two nonzero numbers \(q_j(w_j-a),q_k(w_k-a)\) would have to sum to zero, impossible for all three pairs. There are therefore just two other distinct values \(u,v\). The same equations for every pair drawn from those groups imply constant nonzero \(q\)-values \(q_u,q_v\) within their respective groups, and \(q_u(u-a)+q_v(v-a)=0\). With multiplicities \(m_u,m_v\), the relations \(\sum q_i=0,\ \sum q_i/w_i=0\) give
\[
             m_u q_u(u-a)/u+m_v q_v(v-a)/v=0 .
\]
Thus \(m_u/u=m_v/v\). If both multiplicities were one we would have \(u=v\). At least one group supplies a pair of equal head values with equal nonzero \(q\), hence nonzero sum. Concentrate those two \(q\)-entries onto the later row by the lower triangular row-stochastic mix with coefficients \(q_i/(q_i+q_j), q_j/(q_i+q_j)\) in its changed later row. Ordinary weights there are proportional to \(q\), so this also makes the earlier ordinary weight zero. This is the first safe operation in §2. The active cancelling fibre strictly shrinks, while (2), the zero active ordinary and signed pools, and nonzero \(\mu_\tau\) remain. Repeating must reach (3), since a hard cancelling fibre always has at least three distinct head values. This is a terminating operation on actual raws, not a limiting process.

## 4. Remove the soft cancellation and concentrate all remaining dirty support

If \(B_\tau=0\) with some ordinary weights and \(T(\tau)=0\), every ordinary-weighted dirty row has \(w_i=0\). Split the active fibre into head-zero and head-nonzero parts. If the two \(q\)-sums are zero, the nonzero-head group must have two distinct head values with nonzero \(q\): otherwise its contribution to \(\mu_\tau\) would vanish. Mix the later of such two, using the earlier nonzero head to set its new head to zero (pivot \(a/(a-u)\ne0\) as in (3)). Both rows have zero ordinary weight, so this is safe; the new head-zero row has nonzero \(q'\) on account of its nonzero original \(q\) and pivot. It makes the \(q\)-sums of the two groups opposite and nonzero. Now concentrate each group's \(q\) onto its last active raw by the lower triangular stochastic row with coefficients \(q_i/\sum q_i\) there. The head-zero group is safe by constant head, the nonzero-head group by zero ordinary weight. The surviving second head is necessarily nonzero because the invariant \(q w\)-pool is nonzero. The fibre now has just two active \(q\)-rows, and their ordinary weights are either both zero or carried by the head-zero row.

After these operations, any fibre not already reduced has nonzero active ordinary pool, or all its active ordinary weights are zero. For each with nonzero active pool, concentrate its ordinary weights on the last actual active row with nonzero ordinary weight using a row with coefficients \(b_i/B_\tau\) on the active physical columns. They sum to one and the diagonal pivot \(b_j/B_\tau\ne0\); later active columns with \(b_i=0\) are not used. Its unique weighted active head is now zero by the active \(bw\)-sum, and its \(q'\)-entry remains nonzero at that row. Use these ordinary concentrations simultaneously. For the new \(w'\) every weighted head on the whole tableau is zero, including at previously made exterior rows by (2), and at the already reduced soft fibres by their construction. The original weighted sums of \(w^2,Cw^2\) vanish by \(b\odot w\in M_6\) against \(w,Cw\in E_7\); the new ones vanish pointwise. For any \(z\in E_7\) of zero \(q\)-profile the original local \(bwz\)-sums vanish by (2), and the new ones vanish pointwise. All the required grade-twelve and grade-thirteen defects of §2 are therefore killed. This is a global ordinary cancellation, not an assumption that each old weighted square separately vanished.

Where the active ordinary pool was nonzero, the \(q\)-sum on the other, now unweighted, active rows is the negative of the nonzero weighted \(q\)-entry. Concentrate that sum on the last of those active raws using their \(q\)-ratios as above. Only zero-weight rows are mixed in this step. For a wholly unweighted active fibre the total \(q\)-sum is zero: retain any first active raw and the last active raw \(j\), and change row \(j\) with pivot one to cancel every other active \(q_i\) by the coefficient \(q_i/q_j\) there. Use the coefficient on the first retained raw to make the added off-diagonal coefficients sum to zero. These are causal zero-weight operations; the remaining two \(q\)-entries are opposite nonzero. No operation changes the \(q w\)-pool, so the two remaining active head values differ at each clock. All extra physical raws remain in their original ordering, with their actual transformed weights.

## 5. The final tableau is genuinely max-escape

There are now precisely fourteen \(q'\)-active raws. The true \(E_6'\) trace on them is \(\mathcal P_6(c)+\mathbb Rw'\) by (1) and the actual scalar fifth trace. The dimension is eight: each of the seven distinct labels is represented and the nonzero pair differences obstruct any scalar representation of \(w'\). Thus the subspace of \(M_7'\) supported inside these fourteen raws has rank six. Full \(E_{12}'\) follows without requiring pointwise covariance at grade twelve. The true \(E_7'\) contains the thirteen-dimensional space constant on each pair, since \(M_6'=q'\mathcal P_4\). Its true advancement includes \(w'\mathcal P_6(C)\subset E_{12}'\), whose seven independent differences give the remaining seven dimensions. The stated rank tuple is preserved.

If initially there were no ordinary weights outside the dirty support, the seven dirty pools were all nonzero by the positive degree-thirteen quadrature square. No cancelling-fibre step was then needed. Ordinary concentration keeps a nonzero \(q\)-entry at the unique weighted member of each fibre, and the later \(q\)-concentration touches only unweighted rows. Thus in this case no ordinary weighted exterior row has been introduced. The exact Gauss chronology of the max-escape note therefore applies to the new actual tableau. This normalization preserves the physical order of the rows, but does not assert unchanged identity of the weighted member on each pair.

## Replay

The replay pins the localization theorem and the max-escape endpoint. Both modes verify the triangular extraction, cancellation guards, and finite-rank arithmetic independently. The exact order preservation is the true grade argument in §§1–4. No general width-twenty or Lean-native exclusion is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
