# A nineteen-stage exact order-eleven method on the dependent retained contact

This is a new **real strict nineteen-stage tableau of exact ordinary order eleven**. The original old-\(u\)/raw-\(a\) contact is literal, as is the separate old/raw clock \(w\). The earlier second-adjoint read is proportional to the actual incoming raw row into \(w\), not independent as in the [previous contact construction](../erk12-f15-rough-w-first-old-contact-eh). Both contacts have genuinely separate rows and nonzero assigned weights. This is not an order-twelve tableau and changes neither stage bound.

## 1. Original raw block and three scalar equations

Use the old nine evaluation labels
\[
 0,\ s_0,\ a,\ x_0,\ y_0,\ h,\ e,\ z,\ w
\]
on the first fifteen physical rows, with monic \(K_9\) and the early five-label \(K_5\). The last four raw rows are \(a,b,w,1\), with the first and third of these literally sharing earlier clocks. Set \(T=1-X,\ A=1-a,\ B=1-b,\ S=1-w\). For raw masses \(\lambda_i\), use \(M_{ji}=\lambda_j N_{ji}/\lambda_i\), where \(N\) is the actual strict raw block. Its nonterminal coefficients are
\[
  M_{w,b}=\frac{B^2}{2S},\qquad
  M_{w,a}=\frac{A^2(3B-2A)}{2BS},\qquad
  M_{b,a}=\frac{A^2(A-B)}{B^2}.
\]
The terminal column completion, \(M_{1,i}=T_i-\sum_{j=a,b,w}M_{ji}\), gives \(d_0=0\), for \(d_j=\lambda T^jN-\lambda T^{j+1}/(j+1)\). The actual first pair of \(d_1\) is zero. For \(\nu=(N_{w,a},N_{w,b})\), the first pair of \(d_2\) is \(\lambda_w S(S-2B/3)\nu\); all these are original row identities, not assigned virtual adjoints. Both entries of \(\nu\) are nonzero. Define the physical size-six visible response
\[
 K=(0,K_9(b),0),\qquad
 v_b=K_9(b)/(b-a),\quad v_a=-\nu_b v_b/\nu_a,\quad v_w=0 .
\]
Then \((C-a)v=K\), \(\nu v^{a,b}=0\), and \(Nv=\tau K\) on the three nonterminal coordinates, with \(\tau=-B/(3B-2A)\).

Integrate the eleven scalar cardinals on the nine old labels plus \(b,1\). Split the actual old and raw weights at \(a,w\), with \(\lambda_a=1/10\), \(\lambda_w=1/7\). In the monic degree-eleven scalar node polynomial \(W=K_9(X)(X-b)(X-1)\), the first original scalar equation is \(I(W)=0\), where \(I=I_1\) and \(I_X f=\int_0^X f\). Therefore the scalar sum \(\widehat I\) is exact through degree eleven, and its subsequent errors are
\[
 \epsilon_{12}=-I(XW),\qquad
 \epsilon_{13}=(\textstyle\sum\text{scalar labels})\epsilon_{12}-I(X^2W).
\]
The unique \(b\) mass is \(\lambda_b=m_0/(BK_9(b))\), \(m_0=I(TK_9)\). The actual third-adjoint equation is \(d_3v+13\epsilon_{12}/36=0\), equivalently
\[
 \frac{m_0B^2(A-B)}{4(3B-2A)}+\frac{13}{36}\epsilon_{12}=0 .
\]
Finally the necessary safe no-tap condition is \(I(T(X-a)(X-b)G_\star)=0\), where \(P_\star=K_9/(X-w)\) and \(G_\star=I_XP_\star-K_9/9\). It follows from allowing the true size-nine bush unary to be quiet at the repeated \(w\). This special combination has no strict old high tap because \(P_\star\) vanishes at all earlier donors \(h,e,z\).

For fixed \(s_0,a,x_0,y_0,b,w\), these original three equations are simply linear in the lower three coefficients of the monic \(R_3\) in \(P_\star=K_5R_3\). In particular their signed determinant is about \(1.704420871046269\cdot10^{-16}\) at the certified point. This was a discovery aid, not a polynomial fit accepted as existence: the proof below uses the three **uneliminated** original equations at the actual nodes \(h,e,z\).

## 2. Exact physical lower and higher rows

The variable first-eight opening is pinned to the globally verified [rational symbolic opening](../erk11-fourteen-joint-positive-shifts/head.py). Scaling its true last evaluation to \(s_0\) gives a correct decoder through size five and a three-dimensional size-six scalar defect space: at the normalized scale it consists of the degree-at-most-five polynomials vanishing at \(0,1\) and satisfying the original one-dimensional contact \(\Lambda_\theta=0\). The usual ninth true evaluation at \(a/s_0\) removes one dimension by the old derivative-cardinal \(P_0\), normalized nonzero at that point, as in the [published retained-contact assembly](../erk12-f15-rough-w-first-old-contact-nineteen-ten). The next two actual rows at \(x_0,y_0\) and their original shared old tap use degree-five corrections in the two-dimensional remaining space.

To specify those corrections, the two true lower primitive columns are \(XJ_5\) and a monic \(L_{\rm vis}=XG\) of degree eight, with \([X^7]L_{\rm vis}=[X^8]K_9+a=\ell_7\). The \(J_i\) are monic orthogonal under \(X(1-X)\) on \([0,1]\). Put
\[
 H(p)=\lambda_a(1-a)v_a p(a)+\lambda_b(1-b)v_b p(b).
\]
The first five Jacobi coefficients of \(G\) pay \(\widehat I(TJ_i L_{\rm vis})=H(J_i)\) for \(0\le i\le4\); the top two coefficients are fixed by monicity and \(\ell_7\), and the \(J_5\) coefficient is set to zero. Specifically the \(i=3,4\) scalar errors are \(-\epsilon_{12}\) and \((3-\ell_7)\epsilon_{12}-\epsilon_{13}\), respectively. The exact inverse norms through degree four are \(6,120,2100,35280,582120\). The \(XJ_5\) column gives zero for the same five targets. For the literal raw cardinal actuator \(V_i(L)=I(\kappa_iL)/\lambda_i\) with the four true degree-three cardinals \(\kappa_i\), the weighted Vandermonde for \(\lambda_i(1-c_i)c_i^j\), \(j=0,1,2\), on \(a,b,w\) is nonsingular. It identifies the prescribed nonterminal actuators \(v\) and \(0\) exactly. The actuator's degree-zero moment is exactly \(I(L)\); back-substitution from the five differences \(\lambda TX^j V(L)=\widehat I(TX^j L)\), \(0\le j\le4\), gives all six original pure moment identities \(\lambda X^j V(L)=\widehat I(X^j L)\), \(0\le j\le5\).

The three low equations in the exact root below are the two original \(\Lambda_\theta\) pulls and the equality of the fourth primitive using one common \(y_0\) tap. The physical source polynomials are obtained by integrating a degree-two multiple of \(X(X-1)(X-a/s_0)\), in the normalized scale, at the three actual earlier recipient clocks as in the pinned front. The nonzero two-column \(x_0,y_0\) evaluation determinant makes the two source polynomials a basis of the actual remaining two-dimensional defect space. Cardinal updates at those two real rows therefore give the true \(D_{11}\) decode through size six. Their corrections kill every input through size five, so their actual profiles are truthful evaluations through six. This is why the same early rational opening continues to apply at the new real \(\theta\); no earlier fixed lower tableau is substituted. All four additional old rows are strict. Their true low corrections kill inputs through size five, and their high evaluation contrasts vanish on true inputs through size six.

For the higher source put \(r_i=K_5X^i\) and \(P_i=\operatorname{rem}_{K_9}I_Xr_i\) for \(0\le i\le3\). The physical high corrections \(L_i\) subtract the six causal old taps, three frequencies \(h,e,z\) into \(C_w\), two into \(C_z\), and one into \(C_e\), with each tap multiplied by its real source \(K_5(h),K_5(e),K_5(z)\) before this polynomial form. The code uses \(\mathcal C(L)=I(T(X-a)(X-b)L)\), \(\mathcal N(L)=\nu V(L)^{a,b}\), and \(H_a(L)=V_a(L)-v_a[X^8]L\). It solves the true Vandermonde frequency system for \(\mathcal C(L_i)=0,\ i=0,1,2\), then the actual two \(\mathcal N\) targets at \(i=0,1\) and one \(H_a\) at \(i=0\) with the two original causal pivot matrices. Since the no-tap \(G_\star\) already kills \(\mathcal C\), this gives \(V_w(L_i)=0\) also for \(i=3\). These adjustments do not assert \(\mathcal N(L_2)=0\).

The remaining imposed mixed condition, with \(k=\ell_7-[X^4]K_5\), is
\[
                \mathcal N(L_3+k L_2)+(1/9-\tau)\nu K^{a,b}=0 .    \tag{1}
\]
It is exactly the needed true size-eight paired read of a mixed size-seven input, not an inferred rank count.

## 3. Seven original equations have a guarded real root

After fixing \(a,y_0,\theta\) at their short exact rational values in the root file, vary \(s_0,b,x_0,w,h,e,z\). The seven equations are the three uneliminated scalar equations in Section 1, three original low equations in Section 2, and (1). The finite specification in root4012.json gives a rational center and the code reconstructs its fixed rational inverse preconditioner by midpoint evaluation of the actual derivative. On the radius-\(10^{-95}\) box, outward evaluation gives center move \(<10^{-121}\) and preconditioned error \(\|I-MJ\|_\infty<10^{-49}\); guards are certified over the box including all actually divided affine/physical pivots. Banach's theorem gives a genuine real zero of all seven original equations. Among the eleven scalar labels the separation is \(>.0185\); the three old roots near \(0.3065236326,0.7478064540,0.8923427082\) are distinct. The root file is not a decimal-coefficient tableau. The source reconstructs the real matrix and weights from this isolated root and attaches both raw contacts without any fusion.

## 4. Exact rooted sufficiency through order eleven

For a true input \(t\), use \(p_t=D\Phi_t|_{\mathrm{old}}\), \(f_t=\Phi_t|_{\mathrm{raw}}-p_t|_{\mathrm{raw}}\). The original evaluated old unary gives the remainder of \(I_Xp_t-L_t\) modulo \(K_9\), where \(L_t\) is its actual lower/high primitive correction. The literal raw row has old part
\[
 I_{c_i}D-\sum_{j<i}N_{ij}\operatorname{ev}_{c_j}D+
        \sum_\gamma (V_i(L_\gamma)-L_\gamma(c_i))q_\gamma .
\]
The \(q_\gamma\) are the two original lower and four original high source contrasts. Thus on a true unary
\[
 f_{[t]}=V(L_t)+N f_t+[X^8]p_t\,K_9|_{\mathrm{raw}}/9 .
\]
The actual old cardinals agree with the original unit evaluations. All evaluated old and raw profiles through size six are honest, and every safe tree (all children of size at most five) has a nominal stage profile there. At size seven a non-safe tree is a unary of a size-six child. From the actual two lower columns, on \(a,b,w\) it has \(f_t=-[X^8]p_t\,v\) and \([X^7]p_t=\ell_7[X^8]p_t\). At size eight, the other non-safe cases are a one-leaf root mark of such a size-seven unary, or a unary of a size-seven tree. In the first case \((C-a)v=K\) and the actual degree-nine interpolation remainder give again a discrepancy on the same line. In the second case the paired \(\nu\) value of the literal unary is zero: safe size-seven sources use \(r_0,r_1\), and any mixed source, modulo those two, equals its degree-eight coefficient times \(r_3+k r_2\). The exact \(Nv=\tau K\) and (1) pay this input. All lower contributions are killed by \(\nu\).

Hence \(\nu f_t^{a,b}=0\) through size eight. Since \(V_w\) kills all six old primitive columns and \(K_9(w)=0\), the actual unary at \(w\) has \(f_{[t]}(w)=\nu f_t^{a,b}=0\) for such inputs. Other size-nine cases multiply the one large child's unary by nominal smaller factors at that same clock, and are also quiet at \(w\). Therefore \(d_1 f_t=0\) through size nine and \(d_2 f_t=0\) through size eight by its actual proportional pair and the quiet \(w\).

For \(j=0,1,2\) the original covariance
\[
 b^{\mathsf T}T^j A\Phi_t-\frac{1}{j+1}b^{\mathsf T}T^{j+1}\Phi_t
\]
equals \(d_j f_t\), by pure four-cardinal exactness and cancellation of the continuous primitive \(I(T^jI_Xp_t)=I(T^{j+1}p_t)/(j+1)\); all scalar polynomials have degree at most eleven. These covariances are paid in the needed grades, including \(d_0=0\). For \(j=3\) there is precisely the extra scalar term \(-13\epsilon_{12}[X^8]p_t/36\); the two top coefficients are \(-[X^8]p_t/9\) and \([X^8]p_t/4\), respectively. It is paid through size seven by the actual third equation and low normalization. For \(j=4\) only size six is needed: the scalar primitive terms are exact through their actual degree ten, \(f_t=0\) at the responding raw coordinates, and the true six pure lower moments pay \(\lambda T^4 V(L_t)=\widehat I(T^4L_t)\). No higher mark occurs on a child of size at least six in an order-eleven tree.

Induct on base tree size for its elementary weight with any additional root leaves up to total size eleven. In a safe root all factors are nominal at the weighed old/raw evaluations, so scalar exactness suffices. In any other root there is at most one child of size at least six. Every other child and existing extra root leaf supplies a nominal power of the same clock times its known tree-factor constant. Expanding that clock power in \(T\), the proved original covariances reduce the weighted unary of the large child to its own leaf-marked elementary weights. Those hold by smaller **base** size, even when the marked total degree stays the same. The ideal values satisfy the identical covariance by integration of the nominal monomial. This exhausts all actual rooted trees through eleven, proving exact equalities independently of the outward residual census.

## 5. Literal failure at order twelve and replay

The first lexicographic failed order-twelve tree is the twelve-vertex chain, with elementary-weight defect approximately \(-2.603916327697728573379\cdot10^{-8}\); its outward interval excludes zero. The two original independent recursions both visit all 3,047 through size eleven and all 4,766 of size twelve, with 2,015 separated failures. Independently, \(\mathcal N(L_2)\ne0\) is visible on the literal safe size-eight bush unary. The following unary then gives a nonzero \(w\)-discrepancy and a genuine size-twelve first covariance; a safe size-seven fourth covariance also fails. Thus neither the paired higher rank nor the fourth marks are claimed from the positive order-eleven construction.

Use Python 3, SymPy and python-flint. Out-of-tree, set RK_RESEARCH_DIR to the canonical ai-generated/research. The source checks the pinned published contact front; its variable first-eight input is separately reprovable by running head.py in erk11-fourteen-joint-positive-shifts and comparing head.log.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    for f in symbolic bound_cert physical words trees; do
        python3 -B "$f.py" | cmp - "$f.log"
    done

The file words.py separately verifies both original recursions' 486, 200, 85 and 37 genuine first through fourth marked comparisons, tests the actual low rank and reports two distinct original order-twelve failures. The proof of the order-eleven equalities is Sections 1–4, not mere smallness on the exact root box.
