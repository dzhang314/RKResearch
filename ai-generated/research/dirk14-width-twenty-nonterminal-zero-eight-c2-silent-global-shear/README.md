# Eight zero-pooled pairs, silent fifth rank: simultaneous weight-concentrating shear

**Scoped reduction.** Let a real ordinary order-fourteen width-20 lower triangular tableau lie in the original nonterminal \(C(2)\) window \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\). Suppose the true quadratic adjoint defect \(d\) has exactly eight zero-pooled numerical labels, each represented by two actual dirty rows, and the residual silent fifth alternative \(f_5=3\) of the [exact-pair theorem](../dirk14-width-twenty-nonterminal-zero-eight-c2-exact-pairs/README.md) holds.

We prove an actual order-preserving simultaneous same-clock change that makes each proper numerical label carry ordinary weight on only one of its two physical dirty rows, while retaining all twenty stages, exact order fourteen, \(C(2)\), both original nonterminal marks, and all stated ranks. The resulting pure head vanishes wherever the ordinary weights are nonzero. In the transformed chart:

* At every dirty label there is one head-zero row and one head-live helper. The literal first zero row is the head-zero origin; the later origin peer is an unweighted helper. The ordinary weight of a proper head-zero row is the nonzero ordinary numerical pool at its label.
* The actual scalar row sum on these eight head-zero physical rows is a one-parameter perturbation of the eight-node collocation integration matrix. The true seventh adjoint band is the cyclic \(d\mathcal P_5\) plus one explicit barycentric vector supported on head-zero rows.
* Any suffix containing exactly \(k\) nonzero ordinary weighted rows, \(1\le k\le5\), contains at most \(k-1\) head-live helpers. At most one proper head-zero row can occur before the fifth distinct proper exterior debut, at most two before the sixth.

This is not an elimination of the silent chart. The moving fifth rank is different (its pair vectors need not agree through grade five) and is not included in this shear.

## 1. Simultaneous shear and its genuine order-fourteen cancellation

Use the original exact-pair data. There are four literal joint-zero ghosts \(K\), no weighted cleans, and
\[
            F_5\subset K,\quad f_5=3,\qquad
            F_6=K+w\mathcal P_1(C),\quad F_7=K+w\mathcal P_2(C).
\tag{1}
\]
The earlier theorem pays \([d]_\xi=0\), \([d\odot w]_\xi=\mu_\xi=1/V'(\xi)\ne0\) for the eight distinct-label hull \(V\), and \(b\odot w=dP_3(C)\), \(\deg P_3\le3\). Here bracket notation means the actual sum of the two physical dirty components at the label. Consequently \([b\odot w]_\xi=0\). The two heads at each label differ. All seven nonzero dirty labels have nonzero ordinary pooled weights \(B_\xi=[b]_\xi\), and the literal origin is the earlier physical member of its dirty pair with head zero; its later peer has ordinary weight zero.

For every proper pair \(i<j\) with \(b_j\ne0\), define
\[
       \lambda_\xi\coloneqq\frac{b_i}{B_\xi},\qquad
       S_\xi\coloneqq I+\lambda_\xi\mathbf e_j(\mathbf e_i-\mathbf e_j)^{\mathsf T}.
\tag{2}
\]
The guard \(1-\lambda_\xi=b_j/B_\xi\ne0\) holds. Leave the proper pairs with zero later weight, and the origin pair, unchanged. Take the product \(S\) of these disjoint row operations and put \(A'=SAS^{-1},\ b'=S^{-\mathsf T}b\). The operations commute because their two-row supports are disjoint. The change is invertible, lower triangular, row-stochastic and commutes with the actual diagonal clock. Thus both \(A'\) and the scalar clock values have the correct chronology, \(C(2)\) holds again, and the true first adjoint defect \(D_1'=0\) is preserved by conjugation. The weight operation on a transformed pair gives \(b_i'=0,b_j'=B_\xi\). On every pair the actual marked vector changes to \(d'=S^{-\mathsf T}d\); the opposite nonzero entries of a zero-pooled pair remain opposite and nonzero (both scale by \(1/(1-\lambda_\xi)\) on a transformed pair). The four literal ghosts are unchanged.

This differs from the [single-pair shear](../dirk14-degree-six-causal-same-clock-shear/README.md) with later ordinary weight zero: here the later weight is allowed nonzero, and the high-grade elementary-weight errors cancel **across the actual pairs**, not separately at each changed row.

Let \(x,y\) be actual coordinate vectors, and let \(\Delta_\xi x=x_i-x_j\) on the original physical pair of label \(\xi\). The product defect is
\[
   (Sx)\odot(Sy)-S(x\odot y)
      =-\sum_{\xi\ {\rm transformed}}
           \lambda_\xi(1-\lambda_\xi)\Delta_\xi x\,\Delta_\xi y\,\mathbf e_{j(\xi)} .
\tag{3}
\]
Unary extension is exactly covariant since \(A'S=SA\). The original \(F_5\subset K\) means every rooted numerical stage vector through grade five agrees on both peers (its scalar profile is equal there and its pure remainder zero). Thus the usual rooted sum and extension induction gives exact covariance \(\Phi_t(A')=S\Phi_t(A)\) through grade eleven: a first nonzero product error in (3) requires both grades at least six, hence total grade at least twelve. This also preserves all relevant \(E_j,F_j\) dimensions and their actual transformed spaces through grade eleven, since \(S\) fixes scalar polynomial evaluations.

For the two remaining grades it is important to use the actual head differences. For \(x\in E_6\), \(\Delta_\xi x=\Delta_\xi w\,q_x(\xi)\) for some ordinary polynomial \(q_x\) of degree at most one by (1); for \(E_7\) the degree cap is two. On every transformed pair,
\[
 \begin{split}
 b_j'\lambda_\xi(1-\lambda_\xi)(\Delta_\xi w)^2
       &=\frac{b_i b_j}{B_\xi}(w_i-w_j)^2\\
       &=b_i w_i^2+b_j w_j^2 ,
 \end{split}
\tag{4}
\]
using \(b_i w_i+b_j w_j=0\). The same-expression pooled square on every untransformed pair is zero: a proper pair with \(b_j=0\) has \(b_i=B_\xi\ne0\) and \(w_i=0\); the origin pair has its first head zero and second weight zero. Thus ordinary weight pairing of (3), for original grades \(6,6\) or \(6,7\), is
\[
                  -\sum_\xi [b\odot w^{\odot2}]_\xi\,
                                      q_x(\xi)q_y(\xi).
\tag{5}
\]
This is zero. Indeed \(w,Cw\in F_6\) and \(C^2w\in F_7\) in (1); the genuine products show
\[
                    b^{\mathsf T}(w^{\odot2}p(\mathbf c))=0
                                         \qquad(\deg p\le3)
\tag{6}
\]
using grades at most thirteen (for the cubic multiplier use \(Cw\) times \(C^2w\)). In particular this assertion uses the genuine grade-six membership of \(Cw\), not an extrapolated formal seventh grade.

For clarity, enumerate all possible first discrepancy terms in rooted vectors of grades twelve and thirteen. At grade twelve they are products of two original grade-six factors in (3), since all lower grades are covariant. At grade thirteen, new product terms can be grade six times grade seven, whose ordinary-weighted errors vanish by (5)--(6). A grade-twelve error can additionally be advanced by one unary extension, or multiplied by a grade-one factor; leaf factors are the identity. The unary advancement is killed by \(b'^{\mathsf T}A'=b'^{\mathsf T}(I-C)\), the true \(D_1'=0\): it multiplies the grade-twelve expression (5) by \(1-\xi\). The grade-one factor is the scalar clock, likewise multiplying it by \(\xi\). Both still use only degree-at-most-three moments in (6). A product of two error terms cannot occur within the grade-thirteen budget. This enumeration is also an induction on the binary rooted sum and extension syntax; multi-child rooted sums are obtained by successive binary products.

Hence every original elementary weight through grade thirteen (order fourteen) is exactly preserved, even though pointwise covariance is only asserted through grade eleven. The original terminal row has nonzero weight and must be the later member of a proper pair (the later origin weight is zero). Its new weight is its nonzero ordinary pool, so both terminal marks remain. The original rank tuple and \(C(2)\) remain as well.

## 2. The canonical weight-supported chart

From now on use only the transformed tableau, and omit primes. Its genuine head is the transformed pure head \(w'=Sw\), with unchanged pooled \(b w=0\) and \(d w=\mu\): these weighted local pairings are invariant under the inverse transpose and ordinary transformation at each label. Thus on every proper dirty label the unique weighted peer has head zero, and the other peer has nonzero head. At the origin the earlier literal first head is zero and the later weight zero, as before. Let \(Z_\xi\) denote the unique head-zero dirty row at label \(\xi\); \(H_\xi\) denotes the unique head-live dirty helper. This notation labels actual physical rows, not a reordered method. All helpers have ordinary weight zero. For every label,
\[
                  b_{Z_\xi}=B_\xi,\quad b_{H_\xi}=0,\qquad
                  d_{H_\xi} w_{H_\xi}=\mu_\xi\ne0 .
\tag{7}
\]
The genuine ranks and head bands (1) are unchanged. Ordinary scalar quadrature is the numerical \(B_\xi\)-rule on the eight labels, and remains exact through degree thirteen. For a proper label the sign of \(B_\xi\) agrees with that of \(\xi\): testing by \(X\prod_{\eta\ne0,\xi}(X-\eta)^2\) uses degree thirteen and gives the strictly positive scalar integral of a positive-weight square. No sign premise is needed below.

The actual seventh annihilator takes a particularly simple form. For any \(z\in M_7=\operatorname{Ann}E_6\), the literal ghost values are zero because \(K\subset F_6\subset E_6\). Annihilation of \(w,Cw\in F_6\) means that the label vector \(z_{H_\xi}w_{H_\xi}\) has vanishing moments through degree one. By the eight-label barycentric rule it has form \(\mu_\xi P(\xi)\), with \(\deg P\le5\). Equation (7) yields \(z_{H_\xi}=d_{H_\xi}P(\xi)\). Subtract the actual \(d P(C)\in d\mathcal P_5\subset M_7\). The remainder is supported on head-zero rows and annihilates scalar polynomials through degree six, hence is proportional to the vector \(\mu_Z\) supported there with values \((\mu_Z)_{Z_\xi}=\mu_\xi\). It vanishes on every helper and ghost. The six-dimensional cyclic band has a genuine one-dimensional extra direction. Therefore
\[
                      M_7=d\mathcal P_5(C)+\mathbb R\mu_Z .
\tag{8}
\]
This is an actual row-support description, not merely a statement about numerical pools.

## 3. The exact effective scalar matrix

At every head-zero row, all \(F_7\) values vanish by (1). In particular it receives no tap from any literal ghost, because \(AK\subset F_7\) with actual \(K\subset F_6\). Define the effective scalar matrix indexed by the eight distinct labels,
\[
                  \widehat A_{\xi\eta}
                        \coloneqq A_{Z_\xi,Z_\eta}+A_{Z_\xi,H_\eta}.
\tag{9}
\]
No triangularity is asserted for this matrix: its two physical columns at each label can occur on opposite sides of a receiver. At a head-zero row the ordinary scalar primitive error for degree-at-most-six polynomial input lies in \(F_7\) and vanishes. Consequently
\[
                      \widehat A p(\mathbf c)=Jp(\mathbf c)
                                      \quad(\deg p\le6).
\tag{10}
\]
Here and only for label formulas the clock column stands for evaluations at the eight distinct labels. The weights are \(B_\xi\).

The true signed primitive discrepancies give its exact adjoint scalar law too. For a reflected polynomial of degree \(m\le5\), the discrepancy \(A^{\mathsf T}(b q(I-C))-b Jq(I-C)\) belongs to \(d\mathcal P_{m-1}(I-C)\) (zero for \(m=0\)): this is \(D_1=0\) together with the actual cyclic \(M_{m+1}\). Sum this row equation over the two dirty peers of each label. The numerical \(d\)-pools are zero and all ordinary weights are carried by head-zero rows; thus in forward variable form,
\[
                 \widehat A^{\mathsf T}(B q(\mathbf c))
                      =B \left(\int_X^1 q(x)\,dx\right)(\mathbf c)
                                      \quad(\deg q\le5).
\tag{11}
\]
Weights in this equation multiply pointwise.

Write \(\ell_\eta(X)\) for the usual degree-seven cardinal polynomial of the eight-label hull, and \(J_8\) for their integration matrix \((J_8)_{\xi\eta}=\int_0^\xi\ell_\eta(x)\,dx\). The difference \(\widehat A-J_8\) kills the seven-dimensional scalar evaluation space through degree six by (10); its rows are multiples of the barycentric \(\mu^{\mathsf T}\). Hence \(\widehat A=J_8+v\mu^{\mathsf T}\) for a column \(v\).

Also \(J_8\) itself satisfies (11): for \(\deg p\le7,\deg q\le5\), ordinary exact quadrature applies to both \(q Jp\) and \(p\int_X^1q\) (degree at most thirteen), whose integrals agree by exchanging integration order. Every eight-label value column is represented by \(p\) of degree at most seven, so this proves (11) for \(J_8\). Their difference thus gives that \(B\odot v\) annihilates powers through five, hence \(B_\xi v_\xi=\mu_\xi(a+\gamma\xi)\). Both \(\widehat A\) and \(J_8\) have zero row at the literal origin \(Z_0\), so \(v_0=0\), forcing \(a=0\) even if \(B_0=0\). Every proper \(B_\xi\ne0\). We have established the exact one-parameter formula
\[
 \widehat A=J_8+v\mu^{\mathsf T},\qquad
               v_0=0,\qquad v_\xi=\gamma\,\frac{\xi\mu_\xi}{B_\xi}
                                                  \quad(\xi\ne0).
\tag{12}
\]
In particular a zero in this scalar matrix caused by both of its physical columns occurring after the receiver must be a zero of this explicit one-parameter expression, not a free scalar parameter. Nothing here claims that the smaller matrix is a lower triangular order-fourteen RK method.

## 4. Two chronology restrictions in opposite directions

**Forward.** Delete the four literal masks only as a principal exterior array \(T\). From the actual grade-six inclusion of \(K\), \(Tp-Jp\in w\mathcal P_2\) for degrees at most six, as in the [pair-prefix proof](../dirk14-width-twenty-nonterminal-c2-high-live-and-pair-prefix/README.md). In particular every head-zero row reads exact scalar primitives through degree six without any omitted mask. There is no completed pair before the fourth proper exterior debut, and its first three proper witness heads are nonzero by that previous proof. Here there is also no proper head-zero row at all before the fourth debut (the only preceding exterior rows are the literal origin and those first three witnesses).

Before the fifth proper distinct exterior debut, at most one proper head-zero row can occur, even if its head-live partner is still later. Indeed, use \(p=XV_4\) for the first four proper distinct label hull. All scalar inputs \(p,Xp\) vanish through that whole prefix. At a head-zero row its primitive output for each is exactly zero. The polynomial \(J^2p=XJp-J[Xp]\) would have triple roots at any two distinct such proper labels and at least a double root at zero, impossible for degree seven. Before the sixth debut, at most two such rows can occur: use \(p=XV_5\), whose primitive has degree seven and double roots at each such label and origin. Three proper head-zero labels would yield eight root multiplicities. Unlike a bound on completed pairs, these claims constrain head-zero rows even when they are the first occurrence of a label.

**Reverse.** Take any physical suffix containing exactly \(k\) rows with nonzero ordinary weights, where \(1\le k\le5\). Its weighted rows have \(k\) distinct reflected labels \(y_r=1-c_r\) by the concentrated gauge; the last one is the actual terminal row and its reflected clock is nonzero by the original nonterminal guard. Write \(P(Y)=\prod_r(Y-y_r)\), of degree \(k\). The genuine signed primitive discrepancy
\[
              A^{\mathsf T}(bP(I-C))-b JP(I-C)
\]
lies in \(M_{k+1}=d\mathcal P_{k-1}(I-C)\). Indeed every monomial of degree \(m\le k\) has that discrepancy in \(M_{m+1}\), by scalar polynomial integration by parts at the genuine ordinary order budget. The constant term is zero by \(D_1=0\).

On every helper in the suffix the \(A^{\mathsf T}\) term is zero by physical triangularity (every later nonzero weighted row is a root of \(P\)) and its own ordinary weight is zero. Its actual nonzero \(d\)-entry forces the representing polynomial of degree at most \(k-1\) to vanish at that helper's reflected clock. All helpers have distinct numerical clocks, so if there were \(k\) or more, that polynomial would vanish identically. Evaluate the same discrepancy on the suffix's \(k\) weighted rows: their weighted \(A^{\mathsf T}\) terms are all zero too, hence \(JP(y_r)=0\) for every one of them. The derivative of \(JP\) is \(P\), so it would have \(k\) distinct double roots. Its degree is \(k+1\); this is impossible for \(k\ge2\). For \(k=1\), the sole root is the actual last reflected clock \(y\ne0\), and \(J(Y-y)(y)=-y^2/2\ne0\). Thus in all cases the suffix contains at most \(k-1\) helpers.

This exact reverse bound uses individual actual \(d\)-support, not nonzero numerical pools. It relies on the concentrated ordinary weights and covers \(k\le5\), with no corresponding claim for \(k=6\) where \(M_7\) has the extra dimension (8). Both chronology restrictions and the effective matrix (12) apply to the exact transformed order-fourteen method, rather than to an unverified approximate or projected tableau.

## Replay

The shared verifier pins the prior actual rank and shear facts. Exact symbolic pair arithmetic checks (2)--(4) and the concentrated weight/mark guards, and rational polynomial controls check the barycentric and scalar integration identities. Preservation of every rooted elementary weight uses the grade induction and paid global cancellation (5)--(6), not just those rational controls. No new native Lean module or unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
