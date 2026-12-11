# Low rank \((12,15,19)\): the two escaping adjoint directions and the seven zero-pooled labels

**Scope.** Let an original real ordinary lower triangular twenty-stage Runge–Kutta tableau have order fourteen and genuine grades
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,15,16,17,18,19,20).
\]
We treat the branch in which the subspace of the true seventh adjoint space supported on the quadratic generator's physical support has dimension six. This is a support condition, not a claim about just the two chosen generators. We give the physical count, a clean count exclusion, and an order-preserving weight concentration in its seven-label zero-pool case. If there are no ordinary weights outside that support, all dirty labels are then seven proper Gauss nodes, and every dirty label must have appeared before the second physically weighted row. These are scoped restrictions, not an exclusion of \((12,15,19)\).

## 1. What the actual ranks pay

The grade is tree order minus one, \(M_j=\operatorname{Ann}E_{13-j}\), \(F_j\) is the genuine pure grade space, and \(C\) is the diagonal of the actual abscissae. Lower triangularity and the known [nineteen-stage result](../dirk14-width-nineteen-original-complete-audit/README.md) imply that the actual terminal ordinary weight is nonzero. Indeed a zero last output weight allows an exact terminal trim. Full \(E_{12}\) gives original \(D_1=A^{\mathsf T}b-(I-C)b=0\). The [original rank relation](../dirk14-width-twenty-original-terminal-rank-ingress/README.md) at \(e_6=12\) gives \(f_6=5\), original \(C(2)\), a literal first zero row at clock zero, \(f_3=1\), and \(f_5\in\{3,4\}\). The grade-seven direct scalar split \(E_7=\mathcal P_7(c)\oplus F_7\) follows from the degree-thirteen ordinary pairings and the literal first row: a scalar grade-seven pure vector has profile a multiple of \(L_7\), the shifted Legendre polynomial, which cannot vanish at zero unless the multiple is zero. Thus \(f_7=7\).

In reversed chronology let \(N\) be the reversed transpose of \(A\), \(Y=I-C\) in that order and \(v=b\) reversed. In the nonterminal case the true quadratic defect \(q=D_2\) has first entry \(b_s(1-c_s)^2/2\ne0\); the [original reflected low-support argument](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md#1-the-original-five-rank-reflected-flag-and-its-minimum-support) excludes one through four actual labels of \(q\). That part of the argument uses \(D_1=0\), the actual first entry, the true ranks \(1,2,3,4,5\) in \(M_2,\ldots,M_6\), and exact ordinary scalar moments; it does not use \(e_6=13\).

If the terminal is at one, the [terminal normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#3-a-genuine-quadratic-adjoint-generator-when-e_715-but-e_11-is-nonfull) supplies an order-preserving array with \(D_1=D_2=0\) and last column zero, leaving original ranks and all actual data through \(E_{12}\) unchanged. Its \(q\) is any nonzero generator of \(M_2\), not its now-zero \(D_2\). The normalized support test in that reference gives at least five labels, with all of \(M_2,\ldots,M_6\) terminal-zero; those statements use \(e_7=15,e_{11}=19\), not \(e_6=13\). The terminal axis is in \(E_7\) and not in \(E_6\) (its grade-six scalar profile would pair to zero against the positive \((1-x)\)-weighted Gram). Hence the true terminal-zero \(M_7^0\) in this case has rank seven. We may use the normalized array for both the reversed detector and the change of coordinates below.

In both cases the true unit clock steps now yield
\[
 M_j=q\,\mathcal P_{j-2}(C)\quad(2\le j\le6),\qquad M_7\supset q\,\mathcal P_5(C).
\]
Here and below a polynomial times a coordinate vector means entrywise multiplication by its scalar evaluation. The \(M_6\) band gives signed \(q\)-moments through degree eleven. Thus either all numerical \(q\)-pools are zero, or at least thirteen are nonzero, by Vandermonde after summing at equal labels.

For completeness the causal estimate for the small all-zero counts is as follows. Let \(W\) be the invariant span of the actual same-clock \(q\) restrictions, of dimension \(n\) where \(n\) is the physical support's numerical label count. They sum to zero. In reverse chronology project each fibre at its earliest nonzero pivot along that block, and let \(\pi\) delete the pivots after this compensation, \(E\) reinsert zero at the pivots. The projection \(Q=I-E\pi\) is causal, clock commuting, and its range is \(W\). In particular \(\beta=\pi v\) inherits exact reflected scalar moments and \(N'=\pi NE\) is lower triangular. For scalar \(P\) of degree at most six the projected discrepancy for the primitive \(JP(x)=\int_0^xP(t)\,dt\) lies in
\[
 \pi \widetilde M_7+\pi NW,\qquad
 \widetilde M_7 =
 \begin{cases}M_7,&\text{nonterminal},\\ M_7^0,&\text{terminal normalized}.\end{cases}
\]
This follows by subtracting \(\pi NQ(vP(Y))\) from the true projected discrepancy. In the terminal representative the true discrepancy belongs to \(M_7^0\) because its literal first reverse column is zero and its clock is zero. The ordinary moments give three distinct proper retained scalar detections of nonzero \(\beta\). The inputs \(x(x-a)(x-t)(x-u)\mathcal P_2\) vanish through the third such detection and produce three independent primitive values there, by four double roots in degree at most seven. Thus the displayed range has rank at least three. If \(n=5\) then \(W=M_6\) and \(NW\subset\widetilde M_7\), giving rank at most two. If \(n=6\) then \(q\mathcal P_5=W\subset\widetilde M_7\); the upper bound is \(\dim\widetilde M_7-6+(6-5)\), using \(NM_6\subset\widetilde M_7\). This excludes six **only** in the normalized terminal case. The nonterminal six-label all-zero case remains allowed by this test.

Write \(S=\operatorname{supp}(q)\) for the physical support. Our premise is
\[
 \dim\{r\in M_7:\operatorname{supp}(r)\subset S\}=6.
\]
By the paid label count the supported subspace is exactly \(q\mathcal P_5\). For each genuine \(x\in E_5\), \(q\odot x\) kills \(E_6\) by the true \(5+6=11\) products and is supported on \(S\). Consequently
\[
                       E_5|_S=\mathcal P_5(c)|_S.
\tag{1}
\]
Also \(\dim E_6|_S=|S|-6\).

The forward two-detector proof gives noninvariance of \(F_5\) when \(f_5=4\): if it were invariant, causally project along it and use \(x(x-a)(x-t)\mathcal P_1\) at the first two retained proper scalar detections. The actual degree-five errors advance into \(F_6/F_5\) of rank one, too small. When \(f_5=3\), the same noninvariance follows by the incoming cut: \(f_4=2\), and if \(F_5\) is invariant, impose the one linear condition that the omitted scalar input in this two-parameter family belongs to \(F_4\). Then both its true degree-five primitive discrepancy and the omitted advance are killed by the projection, whereas the two independent primitives cannot both be zero on a nonzero one-cut input. In either case projection over a genuine invariant pure space uses its earliest single-clock echelon pivots and retains the ordinary scalar moments because the \(b\)-functional kills the removed space. The two primitive values are independent by three distinct double roots in degree at most five. It follows that
\[
 E_6=E_5+CE_5\quad(f_5=4),\qquad
 E_6=E_5+CE_5+\mathbb Rw,\quad w\in F_6\quad(f_5=3).
\tag{2}
\]
For \(f_5=3\) the first two spaces form the scalar sum with \(F_5+CF_5\), which has rank four, so this uses just one genuine additional sixth direction.

If \(n\ge7\), (1)–(2) give thirteen dirty raws for \(f_5=4\), or thirteen or fourteen for \(f_5=3\). In the first case the true \(E_6\) trace is \(\mathcal P_6\). There is no same-clock repetition in a scalar sixth trace on \(S\): a difference would be a nonzero single-clock element of \(q\mathcal P_5\), which cannot be supported on just one among at least seven labels. If the pools are zero and \(n\ge7\), the count forces exactly seven labels, fourteen dirty raws in seven actual pairs, \(f_5=3\), and the non-scalar sixth trace. If \(n=6\), only the nonterminal zero-pool chart is allowed; there are twelve dirty raws when \(f_5=4\), and twelve or thirteen when \(f_5=3\). A thirteen-raw count in this case means one triple; any two-raw fibre has equal \(E_6\) profiles since its local \(q\) block already belongs to \(q\mathcal P_5\). No seven-double normalization is imported into that survivor.

## 2. When exterior ordinary weights are too few

Let \(m\) count distinct clocks of the actual exterior weighted rows \(\{i\notin S:b_i\ne0\}\), and let \(G\) be their monic hull (equal to one if none). These are not necessarily different from dirty clocks. For \(f\in F_5\), write its true polynomial profile \(P\) on \(S\) using (1), and \(bf=qT\) with \(\deg T\le3\). Pointwise \(bP-qT\) is supported on the exterior weighted rows. Testing it gives
\[
 \int_0^1 P(x)Q(x)\,dx
   = \sum_{i\notin S} b_iP(c_i)Q(c_i)\quad(\deg Q\le8).
\tag{3}
\]
This spends actual ordinary degree at most thirteen and signed degree at most eleven. In particular \(GP=0\) if \(m\le1\): use \(GQ\) as test for \(\deg Q\le6\) and \(\deg(GP)\le6\). If \(m=2\), the same test makes \(GP\) a multiple of \(L_7\). This multiple is zero when \(G\) vanishes at zero or one, or the literal first row is dirty so \(P(0)=0\).

Whenever this proves that every \(F_5\) vector vanishes on \(S\), \(f_5=4\) is impossible. By (2) its true \(F_6\) would vanish on \(S\) too. All \(F_6\) vanish on every literal exterior weighted row, by \(bF_6\subset M_6\). Hence \(F_6\) would be supported on the literal exterior joint-zero axes other than the first. Their span \(K\) lies in \(F_7\): each such axis lies in \(E_7\) because \(M_6=q\mathcal P_4\), its scalar profile is orthogonal to \(\mathcal P_6\) by its zero output weight, and the profile also vanishes at the actual first clock. Thus its scalar profile is zero.

In fact \(F_6\subset K\subset F_7\) for such a physical mask is impossible. If \(k=\dim K\), take the first three distinct proper clocks \(a,t,u\) in the unmasked physical order and \(p=x(x-a)(x-t)(x-u)\mathcal P_2\). The ordinary scalar moments ensure enough unmasked clocks. Impose that the actual masked part of \(p(c)\) lies in \(F_6\), at cost at most \(k-5\) linear conditions. Subtract it before applying \(A\). The actual input is zero through the third unmasked pivot, and the true grade-seven primitive discrepancy of this subtracted input lies outside the mask in the trace of \(F_7\): both the original scalar discrepancy and the advance of the subtracted \(F_6\) mask lie in \(F_7\). Its three values span at least \(3-(k-5)=8-k\) dimensions by the same double-root argument, whereas the outside \(F_7\) rank is \(7-k\).

This also excludes any scalar-sixth trace with \(f_5=3\) if \(m=0\), or if \(m=1\) and the sole exterior weighted label is zero or one or the literal first row is dirty: the grade-six version of (3) has \(\deg P\le6\), \(\deg T\le4\), and tests through seven. With \(m=0\) it directly gives \(P=0\). With \(m=1\) it makes \(GP\) a multiple of \(L_7\), killed by the stated anchor. Thus in those cases \(F_6\subset K\) directly. This uses neither invariance of \(F_6\) nor an identification of \(F_7\) with its single clock advance.

## 3. Genuine simultaneous weight concentration at seven zero-pooled labels

Suppose now that the numerical \(q\)-pools are all zero and there are exactly seven labels. The physical count gives disjoint actual dirty pairs. The vector \(w\) in (2) has a nonconstant trace on at least one pair, since every scalar function on the seven labels is represented by \(\mathcal P_6\). Its actual pooled \(q\odot w\) kills \(\mathcal P_5\) by \(q\in M_2,w\in F_6\), so it is a nonzero multiple of the seven-label barycentric vector. In particular it is nonzero on every label. Each actual pair's \(w\)-values differ. The map that takes an \(E_7\) column to its seven \(q\)-weighted pair differences has image in the annihilator of \(\mathcal P_4\) by \(M_6=q\mathcal P_4\). This has rank two, and the real \(w,Cw\) give two independent difference columns. Thus the true pair differences of every \(E_6\) vector are one common scalar multiple of the \(w\) differences, and those of every \(E_7\) vector are the \(w\) differences multiplied by one common affine polynomial. These claims concern actual pair differences, with no assumption on the common value at a pair.

The real \(bw\in M_6\) pools to zero on each pair. For pair \(i<j\), write \(B=b_i+b_j\). If \(b_j\ne0\), necessarily \(B\ne0\), since the \(w\) difference is nonzero. Mix the rows by the lower triangular pair map
\[
 \mathsf S_{ij}=\begin{pmatrix}1&0\\[2pt] 1-t&t\end{pmatrix},
 \qquad t=b_j/B\ne0 .
\]
Leave pairs with \(b_j=0\) unchanged; combine all operations over the disjoint pairs into \(\mathsf S\), acting as the identity outside. Set \(A'=\mathsf S A\mathsf S^{-1}\), \(b'=\mathsf S^{-\mathsf T}b\), and \(w'=\mathsf S w\). This is lower triangular in the original physical chronology, is row-stochastic as a change of coordinates and commutes with \(C\), so all clocks and \(D_1'=0\) transfer. Ordinary weights on a changed pair become \(0,B\); the two opposite \(q\)-entries stay opposite and nonzero, both scaled by \(1/t\). The unique ordinary-weighted member at every label with \(B\ne0\) has \(w'=0\) by the pooled \(bw\) equation. On a pair with \(B=0\) both original weights must have been zero. Exterior \(bw=0\) is unchanged. A nonzero original last weight stays nonzero, since if it belongs to a pair it is the later weight of that pair. The original first zero row remains zero.

The argument is a transfer of the [simultaneous weight-concentrating shear](../dirk14-width-twenty-nonterminal-zero-eight-c2-silent-global-shear/README.md#1-simultaneous-shear-and-its-genuine-order-fourteen-cancellation) to a different true rank window and smaller actual difference bank. For explicit verification, \(\mathsf S\) commutes with extension after conjugation and every original rooted vector through grade five is constant on each pair by (1). Thus exact rooted covariance holds through grade eleven: a first noncovariant product needs both factors of grade at least six. At grade twelve every new discrepancy is a multiple of
\[
                 \delta=(\mathsf S w)^{\odot2}-\mathsf S(w^{\odot2}).
\]
At grade thirteen the only new products use grades six and seven, so their discrepancies lie in \(\operatorname{span}\{\delta,C\delta\}\) by the true pair difference descriptions. An inherited grade-twelve discrepancy may also multiply by the clock or undergo one extension \(A'\). This list follows inductively by rooted sums and extensions; two different new product errors cannot occur in separate branches below grade fourteen. The original \(b w^2\) and \(b Cw^2\) sums vanish because \(bw\in M_6\) kills the actual \(w,Cw\in E_7\). The new sums vanish since \(b'w'=0\) pointwise. It follows that \(b'^{\mathsf T}\delta=b'^{\mathsf T}C\delta=0\); also \(b'^{\mathsf T}A'\delta=0\) by \(D_1'=0\). Every elementary weight through order fourteen is therefore preserved, not just the lower scalar laws.

The true grades through eleven are covariant, and \(q'= \mathsf S^{-\mathsf T}q\) keeps the same physical support and zero pools. Full \(E_{12}\) holds directly after the change: \(E_7'\) contains the thirteen-dimensional space of columns constant on each pair, since this kernel is annihilated by \(q'\mathcal P_4\). The true \(w'\mathcal P_6(C)\subset E_{12}'\) contributes seven independent differences, using the nonzero \(w'\) difference on each pair and the seven distinct labels. The count is \(13+7=20\). The six-dimensional supported \(M_7\) premise is preserved by actual \(E_6\) covariance and the same physical support \(S\).

## 4. No weighted exterior rows: a fixed causal Gauss comparison

Assume here that **every individual exterior weight is zero**. Six dirty labels cannot carry ordinary exact degree-thirteen quadrature, by the square of their degree-six hull. The zero-pool branch is therefore the seven-pair case above. Its ordinary quadrature uses precisely seven numerical labels with nonzero pools, since fewer would likewise contradict a positive square. Their hull is orthogonal to \(\mathcal P_6\), so they are the seven proper roots of \(L_7\), with positive ordinary pools \(B_\xi\) by the squared cardinal tests. In the concentrated representative let \(Z_\xi\) label the unique actual weighted member of each pair and \(H_\xi\) its helper. No reordering is made.

On every \(Z_\xi\), all true \(F_7\) entries are zero: pair a pure vector against \(\mathcal P_6\) using the actual order-fourteen tests and invert the Vandermonde on these seven distinct weighted labels. Let
\(J_7(\xi,\tau)=\int_0^\xi \ell_\tau(x)\,dx\), with \(\ell_\tau\) the degree-six cardinal on the seven-node grid, and let \(\mu_\xi\) be the reciprocal derivative of its monic hull at \(\xi\). Put \(v_\xi=\mu_\xi/B_\xi\). For an exterior physical index \(g\), the genuine adjoint primitive discrepancy through degree five lies in \(M_6=q'\mathcal P_4\) and vanishes at \(g\). Here \(b'_g=0\). Hence the seven taps \(A'_{Z_\xi,g}\) form one column \(\gamma_g v\), since their \(B_\xi\)-weighted values annihilate all scalar powers through five. If \(g\) is later than the first weighted row, this entire tap column is zero. This claim is only about taps **into those actual weighted rows**.

Define the physical pair tap sums \(\widehat A_{\xi\tau}=A'_{Z_\xi,Z_\tau}+A'_{Z_\xi,H_\tau}\). The true scalar primitive laws through grade seven at every \(Z_\xi\) give exactly
\[
 \widehat A_{\xi\tau}=J_7(\xi,\tau)-v_\xi u_\tau,\qquad
 u_\tau=\sum_{g\notin S}\gamma_g\,\ell_\tau(c_g).
\tag{4}
\]
Indeed apply the law to the degree-six cardinal and keep the real exterior taps separately. No triangularity of this seven-by-seven matrix is assumed.

For any three distinct proper Gauss labels \(\xi,\eta,\tau\), the following two normalized entries are unequal:
\[
                      J_7(\xi,\tau)/v_\xi\ne J_7(\eta,\tau)/v_\eta .
\tag{5}
\]
Both exact replay modes check all 210 ordered distinct roles. The shifted \(L_7\), leading coefficient \(3432\), has seven distinct roots modulo \(643\). All denominators in the cardinal integrals and \(v\) are units at that prime, including all seven reduced \(B_\xi\). To justify the reduction as a number-field check, adjoin all roots of the monic hull to \(\mathbb Z_{(643)}\); they are integral and any maximal ideal over \(643\) maps them to the seven distinct displayed residues, because the reduced hull is split and square-free. Thus vanishing of any real algebraic role would give vanishing of one of the reduced roles; all are excluded. A real root order is not used in this check.

Suppose some dirty clock \(\tau\) had not appeared before the second physically weighted row. Its two actual peers would be later than both first weighted rows \(Z_\xi,Z_\eta\); \(\xi,\eta,\tau\) are distinct. Both pair tap sums at column \(\tau\) then vanish by actual triangularity. Formula (4) would give the same normalized entry at those two rows, contradicting (5). This is a chronological restriction even when the earliest member at most other labels is their unweighted helper. It does not rule out having all seven such debuts early.

## Replay

The exact modes pin the original reflected and rank inputs and verify the seven-node comparison both by cardinal integration and by exact Vandermonde solves over the same unramified finite field. The continuous projection, genuine-grade scope, and all-tree shear proof are given above. No Lean-native certificate or unrestricted change to the 20–21 interval is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
