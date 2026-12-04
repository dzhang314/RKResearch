# The full nonneutral protected four/four rank ledger

**Theorem.** In a real nineteen-stage strictly explicit tableau of ordinary order twelve with original protected full-spread flags
\[
 \mathbf b^\top\!A=\mathbf b^\top(I-C),\quad
 (\mathbf b^\top\!A)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5;r,q)=(4,5;4,4),\quad BF_6\not\subset K,
 \tag{1}
\]
the actual dimensions are \((\dim E_8,\dim E_9,\dim E_{10})=(17,18,19)\). Here \(B=\operatorname{diag}(\mathbf b)\), \(C=\operatorname{diag}(\mathbf c)\); \(U,K\) are the maximal clock-invariant subspaces of \(F_6,L_5\), respectively. The invariant line \(K=\mathbb R\boldsymbol\ell^\top\) is supported at one numerical clock. Put
\[
 W_d\coloneqq\operatorname{diag}(\mathbf w),\qquad
 \mathbf w\coloneqq A\mathbf d,\qquad
 \mathbf d\coloneqq A\mathbf c-\mathbf c^{\odot2}/2,\qquad
 Y\coloneqq I-C,\qquad \mathbf h^\top\coloneqq 2\mathbf b^\top Y A-\mathbf b^\top Y^2 .
 \tag{2}
\]
There are two genuinely different cases, distinguished on the original coordinates:

| Assumption | Consequences |
|---|---|
| \(K W_d\not\subset K\) | \(\mathbf h^\top\notin K\), \(\operatorname{Ann}E_8=\langle\mathbf h^\top,\mathbf h^\top C\rangle\). The coupling \(\mathbf b^\top W_d=\mathbf h^\top T(C)/H\) is exact, not just modulo \(K\), for the genuine affine-or-constant \(T\) and nonzero scalar \(H\) below. The signed pools of \(\mathbf h^\top\) at precisely eleven distinct numerical clocks are their barycentric weights up to one common nonzero scalar. |
| \(K W_d\subset K\) | \(K=\mathbb R\mathbf h^\top\), \(T(X)\) is a nonzero multiple of \(X-a\), where \(a\) is the **later positive \(Q\)-root failure**. Here \(\operatorname{Ann}E_8=\langle\mathbf h^\top,\mathbf b^\top W_d\rangle\). The one-clock row \(\mathbf h^\top\) is supported at \(c_{18}\) and on the single actual amplitude \(w_{18}\). Its advance is a nonzero multiple of \((\mathbf b^\top+\mathbf h^\top/(1-c_{18})^2)W_d\). |

In both cases \(\operatorname{Ann}E_9=\mathbb R\mathbf h^\top\). No further sign hypothesis, separate lower bound, assumption on equality of \(a,c_{18},c_2\), or stage deletion is involved. The theorem does not yet exclude either nonneutral case.

## Why a single eighth-grade product is enough

The [invariant advance exclusion](../erk12-nineteen-protected-four-head-invariant-advance/README.md) leaves \(\mathbf w\notin U\). The [original nonneutral complementary theorem](../erk12-nineteen-protected-four-head-escaping-complementary/README.md) provides the genuine cubic marker \(Q\), cubic \(P\) with \(F=QP\), and the head row \(\mathbf s^\top\), with
\[
 \begin{gathered}
 F_6=U+\mathbf w\mathcal P_3(C),\qquad
 U=\langle\mathbf d,\mathbf u_*,C\mathbf u_*\rangle,\quad
 \mathbf w^{\odot2}-P(C)\mathbf w\in U,\\
 W=L_5=\operatorname{Ann}E_6=K+\mathbf s^\top\mathcal P_3(C),\qquad
 L_4=\operatorname{Ann}E_7=K+\mathbf s^\top\mathcal P_2(C),\\
 \mathbf b^\top W_d=\mathbf s^\top T(C)\pmod K,\quad
 BU\subset K,\quad \mathbf h^\top=H\mathbf s^\top\pmod K,\quad
 \mathbf h^\top(P(C)-W_d)\in K .
 \end{gathered} \tag{3}
\]
As usual column/row spaces are identified under transposition when writing \(BU\subset K\); \(\mathcal P_j\) denotes polynomials of degree at most \(j\). The scalar \(H\) can initially be zero, \(T\ne0\) has degree at most one, and \(\mathbf u_*\) is a genuine fifth-grade pure vector; its individual localizations are not promoted to grade five. The signed \(\mathbf h^\top\) kills \(E_9\) and \(h_{18}=-b_{18}(1-c_{18})^2\ne0\). The ordinary row \(\mathbf b^\top W_d\) kills \(E_8\) because \(\mathbf w\) is pure at grade three. The [actual fourth-grade flag](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank) gives the second line of (3); comparison of clock polynomials modulo \(K\) at the many effective labels then gives
\[
            \operatorname{Ann}(E_7+CE_7)=K+\mathbf s^\top\mathcal P_1(C).
 \tag{4}
\]
There are at least ten effective forward labels and the mixed \(\mathbf s^\top\mathbf w^\xi\) is nonzero at every one. Here superscript \(\xi\) restricts a stage vector or row to the actual coordinates of abscissa \(\xi\). Thus a low-degree polynomial multiplying \(\mathbf s^\top\) cannot be in \(K\) unless it is zero: pair with \(\mathbf w^\xi\in K^\perp\) on these labels.

The product \(\mathbf w\odot\mathbf u_*\in F_8\) distinguishes the two possibilities in (4). To see this, the [actual local carrier](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#1-original-head-ranks-and-two-exact-rational-rows) for \(K^\perp\) is spanned on each fibre by \(\mathbf1^\xi,U^\xi,\mathbf w^\xi\). The row \(\boldsymbol\ell^\top W_d\) is supported on the same one clock as \(\boldsymbol\ell^\top\). It already kills \(\mathbf1,\mathbf w,\mathbf d\): the products \(\mathbf w,\mathbf w^{\odot2},\mathbf w\odot\mathbf d\) have true grades at most six. Therefore
\[
 \boldsymbol\ell^\top W_d\notin K
 \quad\Longleftrightarrow\quad
 \boldsymbol\ell^\top(\mathbf w\odot\mathbf u_*)\ne0 .
 \tag{5}
\]

If (5) holds, (4) and the genuine eighth-grade product give \(\dim\operatorname{Ann}E_8\le2\). Moreover \(H\ne0\), since a nonzero \(\mathbf h^\top\in K\) could not kill this product. The independent rows \(\mathbf h^\top,\mathbf h^\top C\) both kill \(E_8\) and thus span its annihilator. The second row \(\mathbf b^\top W_d\) in (3) must be an actual linear combination of these rows. Comparing its clock polynomial modulo \(K\) gives precisely \(\mathbf b^\top W_d=\mathbf h^\top T(C)/H\). Applying the clock spread once more leaves only \(\mathbf h^\top\) at grade nine, and then no row at grade ten. In particular the physical penultimate read satisfies \(Hw_{18}=-(1-c_{18})^2T(c_{18})\); if its clock is off the \(K\)-fibre, \(w_{18}=P(c_{18})\) by (3).

## If multiplication by the cubic preserves the line

Now \(\boldsymbol\ell^\top W_d=w_0\boldsymbol\ell^\top\). We show that \(T(a)=0\) and that \(\mathbf s^\top(\mathbf w\odot\mathbf u_*)\ne0\); neither follows just from a determinant count. The [later positive failure](../erk12-nineteen-protected-four-head-escaping-complementary/README.md#2-any-positive-later-fixed-q-root-needs-a-local-mismatch) occurs at a genuinely effective \(a\). On its actual strict prefix, \(P(a)\mathbf1-\mathbf w\) cannot be matched by \(U^a\), although the constant can there be matched by \(U^a+\mathbb R\mathbf w^a\). Write \(p=P(a)\ne0\). On the fibre split off the actual \(\mathbf d\)-support if present. The [localized split](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md#1-the-actual-supported-d-block-separates) uses only the common low grades and at least six effective labels: \(\mathbf w=0\) on this block, \(\mathbf d\odot\mathbf u_*\) splits its part of \(U^a\), and the mismatch is wholly on the nondirty complement. There the local carrier has dimension three with basis \(1,w,u\), where \(u\) is the restriction of \(\mathbf u_*\). There are three nondirty physical coordinates if that block uses none of \(K\), four if it uses the one available relation. On this block \(\mathbf s^\top u=0\), its mixed read of \(w\) is nonzero, and the true square is \(w^2-pw=\mu u\). The separated \(\mathbf d\)-block has zero ordinary and \(\mathbf s^\top\) pool because its indicator belongs to \(U\), and contributes zero to the mixed product.

Suppose \(T(a)\ne0\). If the nondirty block has no relation, the ordinary local diagonal form has rank two modulo \(u\), with determinant \(\omega_a T(a)M_a\ne0\) on \(1,w\), \(M_a=\mathbf s^\top\mathbf w^a\), and radical exactly \(u\). Since the carrier is the full coordinate block, this radical is the coordinate space of the unscored rows. On the other rows the square gives \(w=0,p\); before the failure such live rows have \(w=p\) (an honest zero would fail immediately). Thus the radical would match \(p-w\) on the entire strict prefix, contrary to the mismatch. If the block has one relation, the [four physical amplitude possibilities](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md#2-exact-four-peer-patterns) apply. Only the **local** parts of that proof are needed: its \(\nu=T(a)M_a/p^2\ne0\), \(\omega_a\ne0\), local square, diagonal \(u\)-radical, genuine mismatch and one local relation all hold here. No constancy of \(T\) away from \(a\), or \(q=3\) adjoint rank, enters that argument. In each of its four possibilities the [actual \(wu\) lies outside the local carrier](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md#3-a-genuine-grade-eight-local-escape-and-the-h-read), contradicting (5) in the present case. Hence \(T(a)=0\). Since \(T\ne0\), it is a nonzero multiple of \(X-a\).

At every other clock \(\xi\), the entire \(\mathbf s^\top\)-read on \(w u_*\) is zero. Indeed multiply its value by \(T(\xi)\) and use (3). The result is the local pairing of \(B\mathbf u_*\in K\) with the true \(\mathbf w^{\odot2}\in E_6\), plus a multiple of the local pairing of \(\boldsymbol\ell^\top W_d\in K\) with \(\mathbf u_*\); both are zero. We next verify that the read at \(a\) itself is *not* zero.

* **No nondirty relation, or a duplicate pair.** In the duplicate case two actual nondirty rows have identical \(1,w,u\) features. Combine equal reads and retain the earlier representative solely for the local linear-algebra argument. This gives three independent coordinates, preserves every prefix match or mismatch (the removed later equation repeated an earlier one), and preserves all pooled values used here. With no relation there are already three independent coordinates. Because \(T(a)=0\), (3) gives \(bw=bu=0\) pointwise on these three coordinates (using the *combined* ordinary weights in the duplicate case). The whole mass is \(\omega_a\ne0\). Consequently there is a unique scored honest coordinate with \(w=u=0\); the other two coordinates are recovered independently by \(w,u\). Both precede the failure: if at most one preceded it, either its nonzero \(u\) could match \(p-w\), or \(u=0\) and the square and raw rank give \(w=p\). The same reasoning shows that neither of these two earlier \(u\)'s is zero. Their \(w\)'s must differ, because their \(\mathbf s^\top\)-weighted \(u\)-sum vanishes, their \(w\)-sum is nonzero, and the following elementary square argument rules out equal amplitudes: a common \(w=p\) has no mismatch, a common zero has no mixed read, and any other common \(w\) forces \(u\) constant by \(w^2-pw=\mu u\), violating the two-coordinate rank. Writing the two signed reads as \(s_1,s_2\), both are nonzero and \(s_1u_1w_1+s_2u_2w_2=s_1u_1(w_1-w_2)\ne0\).
* **A nonduplicate nondirty relation.** Its support has at least three coordinates, all at the same amplitude by \(\boldsymbol\ell^\top W_d=w_0\boldsymbol\ell^\top\). The independent local \(1,w,u\) force exactly three at this amplitude and one at another. The three \(u\)-values are distinct (otherwise a duplicate pair spans the sole relation). Hence the square forces \(\mu=0\), with the two groups at \(0,p\). A member of each group with nonzero \(u\) must occur before the failure: before it a pure combination matches the constant, so all already present zero-amplitude coordinates have a common nonzero \(u\). If only the \(p\)-group were present there would be no mismatch; if only the zero group were present, or if every already present \(p\)-coordinate had \(u=0\), a scalar multiple of \(u\) would match \(p-w\). In particular the singleton's \(u\) is nonzero. It cannot be in the zero group: the group would have ordinary mass \(\omega_a\), since the \(p\)-mass vanishes by \(bw^a=0\), whereas \((Bu)_i=0\) at the singleton (the only relation is on the triple). Thus the singleton is the \(p\) group. Since \(M_a\ne0\), its signed read is nonzero and the local \(s(wu)\) is exactly \(M_a u_{\rm singleton}\ne0\).

In both cases the signed product is nonzero at exactly the one clock \(a\). Since \(\boldsymbol\ell^\top(\mathbf w\odot\mathbf u_*)=0\) but \(\mathbf h^\top\) kills this genuine eighth-grade input, (3) forces \(H=0\). In particular \(\mathbf h^\top\) spans \(K\); its single clock and single amplitude are those of its nonzero physical entry at 18. The nonzero signed product removes a dimension from (4), so \(\operatorname{Ann}E_8=\langle\mathbf h^\top,\mathbf b^\top W_d\rangle\). The second generator is independent modulo \(K\) because \(T\ne0\) at many effective labels. Its clock multiple cannot lie in the same span modulo \(K\), by comparing \(XT\) with a constant multiple of \(T\). The next spread therefore gives exactly \(\operatorname{Ann}E_9=\mathbb R\mathbf h^\top\).

For the final rank, put \(\eta=1-c_{18}\ne0\) and \(\widehat{\mathbf b}^\top=\mathbf b^\top+\mathbf h^\top/\eta^2\). The exact identity
\[
 \widehat{\mathbf b}^\top Y A-\widehat{\mathbf b}^\top Y^2/2
                  =\mathbf h^\top A/\eta \tag{6}
\]
follows from (2) and \(\mathbf h^\top Y=\eta\mathbf h^\top\). If \(\mathbf h^\top A=0\), strict triangularity at the last index with \(\widehat b_iY_i\ne0\) contradicts (6); such an index exists because \(\widehat{\mathbf b}^\top Y\mathbf1=1/2\). Nilpotence then shows \(\mathbf h^\top A\) is not a multiple of \(\mathbf h^\top\). As \(AE_9\subset E_{10}\), this proves \(E_{10}=\mathbb R^{19}\). Moreover \(\mathbf h^\top A\in\operatorname{Ann}E_8\) and its physical 18 entry is zero. Subtracting the unique multiple of \(\mathbf h^\top\) which clears the 18 entry of \(\mathbf b^\top W_d\) gives exactly \(\widehat{\mathbf b}^\top W_d\), since \(\mathbf h^\top W_d=w_{18}\mathbf h^\top\). Thus (6)'s right side is a nonzero multiple of that row. This is an original algebraic identity, not an order assertion about the adjusted weights.

For a useful normalization in this case put
\[
 \boldsymbol\omega^\top\coloneqq\widehat{\mathbf b}^\top W_d,\qquad
 \boldsymbol\rho^\top\coloneqq\mathbf s^\top-(s_{18}/h_{18})\mathbf h^\top .
 \tag{7}
\]
Both rows vanish at 18. The congruence (3) and the nonzero 18 read of the unique invariant line then give
\(\boldsymbol\omega^\top=\boldsymbol\rho^\top T(C)\) **on every physical coordinate**, even if \(c_{18}=a\). This is not division by \(T\) at its zero. In particular the zero-at-18 parts of \(L_4,L_5\) are exactly \(\boldsymbol\rho^\top\mathcal P_2(C),\boldsymbol\rho^\top\mathcal P_3(C)\), respectively.

## Eleven signed abscissae in the nonpreserved case

When \(H\ne0\), \(K\) is at the genuinely effective \(a\) by the [positive-failure theorem](../erk12-nineteen-protected-four-head-escaping-complementary/README.md#3-an-original-multiplicative-restriction-on-the-second-adjoint). Let \(G\) be the monic product of the fixed roots shared with \(TQ\), and \(B_N\) the monic product of the \(N=14-\deg G\) effective head labels. The [exact Cauchy numerator](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#3-exact-rank-saturation-and-supported-comparison-row) gives
\[
 \sum_\xi \frac{\mathbf h^\top\mathbf1^\xi}{X-\xi}
       = H\sum_\xi\frac{\mathbf s^\top\mathbf1^\xi}{X-\xi}
       = \frac{\nu H Q(X)}{G(X)B_N(X)} . \tag{8}
\]
Indeed the localized \(\boldsymbol\ell^\top\) kills its constant. Either \(G\) is proportional to \(Q\), or it also contains a single root \(e\) of \(P\) where \(T(e)=0\). In the latter case \(e\) is not effective: its marker has \(Q(e)\ne0\), \(F(e)=0\), and puts \(\mathbf w^e\in U^e\). In either case (7) is a nonzero constant divided by a monic product of **eleven pairwise distinct linear factors**. There are no further individual nonzero \(\mathbf h^\top\) entries on a zero-pool clock: away from these poles both the mixed and constant \(\mathbf s^\top\)-pools vanish, and \(\mathbf s^\top\) kills localized \(U\). It thus kills the full local carrier and lies in \(K^\xi=0\), since \(a\) itself is an effective pole.

In particular, for any \(\mathbf v\in E_j\), \(0\le j\le9\), interpolate the actual normalized reads \((\mathbf h^\top\mathbf v^\xi)/(\mathbf h^\top\mathbf1^\xi)\) on the eleven poles. Their unique interpolating polynomial of degree at most ten has degree **at most \(j\)**. The reason is the genuine clock-closure \(\mathbf h^\top C^k\mathbf v=0\) for \(k\le9-j\) and the barycentric residues of (7). If the interpolant had degree \(m>j\), multiplying it by \(X^{10-m}\) would pair its nonzero leading coefficient rather than zero. This is exact interpolation of *signed fibre averages*, not an identification of individual stage values across a defective fibre.

Written original-coordinate proof. The prior fixed-root gates and local classifications are cited and pinned; no new numerical or Lean certificate is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B ../erk12-nineteen-nonneutral-four-three-fixed-cubic-firstness/replay.py
