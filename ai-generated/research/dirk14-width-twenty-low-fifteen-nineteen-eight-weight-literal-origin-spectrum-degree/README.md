# Explicit branch eliminants and a degree bound for the literal-origin spectrum

In the [finite-spectrum theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md), a normalized real width-twenty DIRK14 tableau has ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, and a weighted literal origin. Under exactly these hypotheses there is a squarefree necessary polynomial in \(\mathbb Q[\theta]\) of degree at most **2,884,436,974**. Three branches have explicit products of resultants, of degrees at most \(224100\), \(348000\), and \(3447600\), respectively. For the other two branches the degree bound is geometric. None of these bounds counts realizable tableaux. The roots have not been computed, and no inclusion in or from the separate chronology-comparison locus is claimed.

Use the scalar notation and the genuine fourth and fifth equations of the finite-spectrum theorem. Thus \(W_\theta=J_7+\theta J_6\) is the weighted hull, \(v_r=rJ_6(r)\), and the five role labels are distinct nonzero roots of \(W_\theta\). Use \(\mathcal J p(x)=\int_0^x p(s)\,ds\) for the primitive in this proof, to distinguish it from the orthogonal polynomials \(J_k\). The polynomial names used below need only the five role roots, not the other two or any ghost clock. For the all-live cases write
\[
 G\coloneqq \prod_{i=1}^5 r_i\prod_{1\le i<j\le5}(r_i-r_j),
 \qquad (r_1,r_2,r_3,r_4,r_5)\coloneqq(a_1,a_2,a_3,d,e).
\tag{1}
\]
Every role has \(G\ne0\). The all-live fifth scalar determinants have columns \(h,Ch,C^2h,v,\mathcal JP_j\), where \(P_j=x^{j+1}\prod_i(x-r_i)\), \(j=0,1\). Write them as \(T_j\eta+B_j'\) in the fifth head \(\eta\); hence \(R_5=T_0B_1'-T_1B_0'=0\). Here \(B_j'\) is not an ordinary RK weight.

## 1. Three explicit products

The following observation proves that the products are polynomials and bounds their degrees. A symmetric polynomial in the seven roots of \(W_\theta\), with rational coefficients, is a polynomial over \(\mathbb Q\) in the coefficients of its monic hull, and thus in \(\theta\). At large real \(\theta\), six roots converge to the six simple roots of \(J_6\) (apply the implicit function theorem at \(1/\theta=0\)), and the seventh is \(O(|\theta|)\) by the sum of the roots. In a product of factors each depending on only five roots, factors not using the seventh root remain bounded. Each factor using it grows at most by its total node degree. Since the product is already a polynomial, this gives an upper bound on its degree. The same argument works whether a factor is invariant under some permutations of its role labels or the product includes all such permutations.

The modular tests in the pinned Gaussian packets are used only at \(\theta=7/8\), where the hull is proportional to the shifted \(L_7\), and at \(p=6709\). The seven residue roots are distinct and nonzero, and \(v\) has a common unit scaling relative to those tests. This is a check on polynomial coefficients, not on the weight at the origin or on a residue tableau.

### 1.1. One dead among the first three heads

Name the dead clock \(t\), live clocks \(a,u\), and their heads \(X,Y\). Both heads are nonzero. Use the early-dead polynomials \(\phi,\psi\) with both scaled by \(t^{-3}\); their initial coefficients \(\ell_j=\mathcal J(x^j x(x-a)(x-t)(x-u))(t)\) are divisible by \(t^3\) as polynomials in the node variables, by substituting \(x=ts\) in the integral. This scale is a unit at the checked residue and is valid at every actual role. Use \(U_\phi\) interpolating \(Y\mathcal J\phi(a)\), \(X\mathcal J\phi(u)\) at \(a,u\), and analogously \(U_\psi\). Let \(p_0=Xm_a+Ym_u\), where the \(m\)'s are the early Hermite calibrations through \(0,a,t,u\). Use the same fourth formulas \(N,D,X_{\rm row}\) as the pinned early-dead proof, replacing its \(zN\) by \(XYN\). The resulting homogeneous cubic is
\[
 R_4^{\rm h}(X,Y)\coloneqq
 X_{\rm row}\bigl(p_0(d)D+XYN\bigr)-\mathcal Jp_0(d)D^2 .
\tag{2}
\]
The fourth actual equations give \(D h_d=XYN\) and \(R_4^{\rm h}=0\); these are polynomial identities valid also at \(D=0\). Indeed the scalar equations now have affine multipliers \(U_\phi/(XY),U_\psi/(XY)\); eliminating them gives these identities without dividing by \(D\).

In the fifth scalar determinants use the fourth row \( (XYN,dXYN,d^2XYN,Dv_d,D\mathcal JP_j(d))\) and keep the other rows with their actual heads. Call the resulting linear forms in \(\eta\) \(\widehat T_j\eta+\widehat B_j\). Each \(\widehat B_j\) is divisible by \(X^2Y^2\), since the three selected head rows must be \(a,u,d\). Each \(\widehat T_j\) is divisible by \(XY\): the two selected head rows other than the fifth are from \(a,u,d\). The cross-product divided by \(X^3Y^3\) is therefore a homogeneous linear form \(R_5^{\rm h}\), whose specialization \(X=1,\ Y=z\) is the pinned early eliminant (up to the common scalar rescaling above). The actual head pair satisfies both forms.

Set
\[
 A_*\coloneqq
    \bigl(a u(a-t)(u-t)(a-u)\bigr)^2(u-a)^2R_4^{\rm h},
 \qquad
 \beta_a X+\beta_u Y\coloneqq(u-a)R_5^{\rm h},
 \qquad
 E_{\rm early}\coloneqq A_*(\beta_u,-\beta_a).
\tag{3}
\]
These are polynomials over \(\mathbb Q\) in the node variables. The first factor clears the two fixed Hermite denominators and the two affine denominator factors. In the cross-product the constant term \(\widehat B_j\) has no affine denominator because the head columns use row \(d\); \(\widehat T_j\) has at most one factor \((u-a)^{-1}\). This justifies the second clearing. If the linear form is nonzero, \((\beta_u,-\beta_a)\) spans its kernel; if it is zero, the cubic vanishes at \((0,0)\). Thus \(E_{\rm early}=0\) in any actual early role.

Swapping \(a,u\) and the corresponding head variables leaves the calibrated input formulas unchanged. The determinant row swap changes the signs of both determinant coefficients, so \(R_5^{\rm h}\) is invariant as a form under that swap, and \((u-a)R_5^{\rm h}\) gains a minus sign. The kernel vector in (3) then swaps its two coordinates, compensating the swap of the cubic. Hence \(E_{\rm early}\) is invariant in \(\{a,u\}\).

Count node degree with \(X,Y\) held constant, including the dummy variable before evaluation. The scaled \(\phi,\psi\) have degrees \(7,8\); \(\mathcal J\) adds one. The rational degree bounds of \(N,D,X_{\rm row}\) are \(16,16,17\) respectively, before restoring the degree of the indicated affine denominator in \(D,X_{\rm row}\). The Hermite \(p_0\) has rational degree bound zero before restoring its denominator. So the numerator in \(A_*\) has degree at most \(33+12=45\). For the fifth determinant the head columns contribute clock powers of total degree three. The \(v,\mathcal JP_j\) columns contribute \(7,7+j\), and the changed fourth row adds rational degree at most \(16\), whether it is selected in one of those columns or a head column. Hence the cleared cross-product linear form has node degree at most \(33+34+1=68\). Therefore \(E_{\rm early}\) has degree at most \(45+3\cdot68=249\).

At the chosen residue place the early \(R_4(z)\) has full degree three and is coprime to the affine \(R_5(z)\) in every role. This also excludes a common homogeneous root at \(X=0\), including the tested constant-\(R_5\) residues. All clearing factors are units. Thus the product of (3) over unordered live pairs and ordered dead/fourth/fifth labels is nonzero. Of its \(1260\) factors, \(360\) omit the unbounded root; the polynomial has degree at most \(900\cdot249=224100\).

### 1.2. All three live; singular fourth cut

Let \(\boldsymbol\ell,\boldsymbol\iota\) be the coefficient rows of \(L=\chi(d)\), \(I=\mathcal J\chi(d)\) on the first three heads. Set \(\boldsymbol m\coloneqq\boldsymbol\ell\times\boldsymbol\iota\). If \(L=0\) in the actual tableau, \(I=0\) by the fourth equations. When \(\boldsymbol m\ne0\), its line contains the actual first three heads, and all homogeneous equations can be scaled to use \(\boldsymbol m\). Evaluate the fourth quadratic and \(R_5\) on these heads with fourth head \(\zeta\). Write the quadratic as \(-\zeta^2+q_1\zeta+q_0\), and write \(R_5=s_0+s_1\zeta+s_2\zeta^2\). Put
\[
 A\coloneqq s_0+s_2q_0,\qquad B\coloneqq s_1+s_2q_1,\qquad
 E_{\rm sing}\coloneqq G^{72}\bigl(A^2+q_1AB-q_0B^2\bigr).
\tag{4}
\]
The parenthesized expression is the norm of \(A+B\zeta\) in the monic quadratic quotient, since its roots have sum \(q_1\) and product \(-q_0\). It vanishes on a common root. If \(\boldsymbol m=0\), the scalar determinants giving \(R_5\) are identically zero on these first-three heads, so (4) already vanishes.

For precise clearing, write \((a,n)\) for a rational expression expressible as numerator over \(G^a\) with numerator node degree at most \(15a+n\). Products add these pairs, sums take coordinatewise maxima. A Lagrange cardinal on any of the stated node sets including zero has pair \((1,0)\); thus the Hermite functions \(f_i,m_i\) from the pinned all-live proof have \((3,-1),(2,0)\). Explicitly, with \(\lambda_i\) the cardinal, they are the derivatives of
\((1-2\lambda_i'(a_i)(x-a_i))\lambda_i^2\) and \(-(x-a_i)\lambda_i^2\). The latter are also used in the early case. The primitive raises the second coordinate by one. Then \(\boldsymbol\ell,\boldsymbol\iota,\boldsymbol m\) have bounds \((3,0),(3,1),(6,1)\). This gives \(q_0,q_1\) bounds \((17,2),(9,1)\). The coefficient \(s_k\) has bound \((30-6k,40-k)\): the scalar cross-product uses five heads altogether, and its bare node degrees total \(17+18\). Hence \(A,B\) have bounds \((35,40),(27,39)\). The norm has bound \((71,80)\), and (4) is polynomial of degree at most \(1160\).

Permuting the first three labels permutes \(\boldsymbol m\) up to the permutation sign. The product of scalar determinants defining \(R_5\) loses the row permutation sign. A common sign on the first-three heads and \(\zeta\) then scales \(R_5\) by that sign to the fifth power, which squares out in the quadratic norm. Also \(G^{72}\) is unchanged. Thus (4) is symmetric in the unordered first three labels. The pinned singular residue tests have nonzero \(\boldsymbol m\) and coprime quadratic and \(R_5\), so their norm is nonzero. The product over the \(420\) roles, of which \(300\) use the unbounded root, has degree at most \(348000\).

### 1.3. All three live; a fixed unmasked completion before the fifth

Work with \(L=1\). Fix \(r\in\{0,a_1,a_2,a_3\}\) as the completed clock. Its necessary condition is \(F(r-d)=1\); completion at \(d\) itself cannot satisfy that condition. Denote by \(\boldsymbol f\) the coefficient row of \(F\). Define the guard and scaled affine parametrization
\[
 K\coloneqq\begin{pmatrix}\boldsymbol\ell\\ \boldsymbol f\\1&1&1\end{pmatrix},
 \quad \kappa\coloneqq\det K,\quad
 \widehat{\boldsymbol h}(z)\coloneqq
        \operatorname{adj}(K)(1,(r-d)^{-1},z)^{\mathsf T}.
\tag{5}
\]
When \(\kappa\ne0\), every normalized first-three head satisfying the two conditions equals \(\widehat{\boldsymbol h}(z)/\kappa\) for some \(z\). All evaluations in the next display use \(\widehat{\boldsymbol h}\), prior to that division:
\[
 \widehat H\coloneqq \mathcal J\phi(d)-I/(r-d),\quad
 \widehat Q\coloneqq I\bigl(p_0(d)+\widehat H\bigr)-\kappa\mathcal Jp_0(d),
 \quad
 \widehat R\coloneqq R_5(\widehat{\boldsymbol h},\widehat H).
\tag{6}
\]
These are the regular fourth and fifth equations multiplied by \(\kappa^2,\kappa^5\), respectively. They are of degree at most \(2,5\) in \(z\). The clock pole \(r-d\) is allowed, since it is nonzero and divides \(G\) up to sign. Define
\[
 E_{\rm fixed}\coloneqq
 (G^6\kappa)^2\,\operatorname{Res}_{2,5}
                 \bigl(G^{20}\widehat Q,\ G^{38}\widehat R\bigr),
\tag{7}
\]
with the Sylvester determinant using the indicated degree bounds even at degree loss. An actual solution makes the determinant zero if \(\kappa\ne0\), and makes the guard factor zero otherwise.

The pairs of \(\kappa,\widehat{\boldsymbol h},\widehat H,\widehat Q,\widehat R\) are bounded by \((6,-1),(6,-1),(10,-1),(19,-1),(38,30)\). For \(\widehat{\boldsymbol h}\) use the three cofactors in (5) and the single node pole; for \(\widehat H\) apply the ratios in (6); for \(\widehat R\) use five head factors, at most two \(\widehat H\)'s, and the bare node degree \(35\) of the two determinants. In (7) the cleared node degrees are at most \(89,299,600\), and the determinant has five quadratic coefficients and two degree-five coefficients in each term. Thus the node degree is at most \(2\cdot89+5\cdot299+2\cdot600=2873\). Under a permutation of the first three labels, the scaled heads gain the sign of that permutation in addition to relabeling. The sign vanishes in the squared guard and in the resultant (the fifth scalar factor changes by at most sign and occurs twice). The denominator powers are even. The product over \(420\) roles and four choices of \(r\) is symmetric.

At \(6709\) the all-ones row in (5) gives a unit guard in all 140 fourth roles, as verified by the new replay. The parent checks on exactly these affine lines give a full quadratic and coprime fifth scalar eliminant. A constant or degree-deficient second polynomial is harmless for the padded resultant because the quadratic has full degree; there is no added common root at infinity. All clearing factors are units. The product is nonzero, and at most \(1200\) factors use the unbounded root. Its degree is at most \(3447600\).

## 2. Two compact regular systems and their degree bounds

For the no-completion and variable masked-completion cases, use just the five equations \(W_\theta(r_i)=0\) on the nodes and three head variables. Take the open set \(G\ne0\). Impose \(L=1\), substitute
\[
 H\coloneqq\mathcal J\phi(d)-IF,\qquad
 Y\coloneqq p_0(d)+H,\qquad R_4\coloneqq IY-\mathcal Jp_0(d)=0,
\tag{8}
\]
and impose \(R_5=0\) on the heads through \(H\). In particular \(H\) replaces the fourth head and \(\eta\) is eliminated, not a variable of these systems.

For no completion impose both \(E_j=C_0T_j^2-C_1T_jB_j'+C_2(B_j')^2=0\), where \(C(\eta)=\sum C_i\eta^i\) is the fifth diagonal eliminant of the pinned finite-spectrum proof. For masked completion use exactly its masked residue test polynomials, now over \(\mathbb Q\) with \(G_c=dF+1\): the full-mark relation \(FN-G_cM=0\); the feedback relation \(\Xi(e)M+\Lambda E_0=0\); and the scalar and masked-diagonal minors after eliminating \(\eta\) with \(T_0\eta+B_0'\). Here \(M,N\) use the two full-mark quadratics, \(\Xi=\phi-F\chi\), \(\Lambda=\det[h,Ch,C^2h,v]_{\rm first\ four}\). In the scalar minors the two head columns are \((FC-G_cI)h,C(FC-G_cI)h\); the masked-diagonal rows are \((F^2,FG_c,G_c^2,0,-FY)\) and with last entry \(-YG_c\). These are division-free eliminants; no constraint of integrality or nonvanishing is added for the fifth head, a mark, the mask clock, or a fifth scalar coefficient.

Both compact systems still have empty generic geometric fiber. To check this use the same Gauss valuation of \(\mathbb Q(\theta)\) at \(6709\) with residue \(\theta=7/8\). With just five distinct monic-hull roots, they are integral and reduce distinctly: their product factor divides the hull integrally by monic division, and the reduced full hull is squarefree. Starting with a point of either compact system, define \(\delta=I\) and \(h_d=H\). The three genuine fourth equations hold algebraically by \(L=1\) and (8); homogeneously rescale all first-four heads by a least-valuation first-three coordinate as in the pinned finite-spectrum proof. Its quadratic integrality argument, the pole exclusion and the \(L=I=0\) residue exclusion use only the fourth equations and \(R_5=0\), all available here. Thus \(L\) is a unit after that scaling, and the original \(L=1\) heads are integral. The no-completion or variable masked-completion residue equations now contradict the respective unit-ideal checks. The proof needs no reconstruction of \(h_e\) or of a masked clock from the compact equations. It also takes no inverse of the ordinary origin weight.

For degree bookkeeping extend \((a,n)\) to a third coordinate bounding total head degree of the numerator. The same sum and product rules hold; \(\mathcal J\) adds only node degree. The basic bounds are:
 
| Expression | Denominator power | Relative node degree | Head degree |
|---|---:|---:|---:|
| \(F,\ L,\ I\) | 3 | \(-1,\ 0,\ 1\) | 1 |
| \(H,Y\) | 6 | 0 | 2 |
| \(L-1\) | 3 | 0 | 1 |
| \(R_4\) | 9 | 1 | 3 |
| \(T_j,B_j'\) | 6 | \(17+j\) | \(3,\ 4\) |
| \(R_5\) | 12 | 35 | 7 |
| \(E_j\) | 27 | \(34+2j\) | 11 |
| \(M,N\) | 25 | \(45,\ 46\) | 12 |
| \(FN-G_cM\) | 28 | 46 | 13 |
| \(\Xi(e)M+\Lambda E_0\) | 33 | 44 | 15 |
| scalar masked minors, eliminated | 18 | 32 | 8 |
| masked-diagonal minors, eliminated | 25 | 29 | 10 |

For details of the larger entries, \(p_0\) has bound \((2,0,1)\), \(\Xi\) has \((6,-1,2)\), \(\widetilde p=p_0-Y\chi\) has \((9,0,3)\), and \(1-F(x-d)\) has \((3,0,1)\). Thus \(C_0,C_1,C_2\) have respective bounds \((15,0,5),(12,0,4),(3,0,1)\). A scalar determinant has bare node degree \(0+1+2+7+(7+j)=17+j\). Its head columns other than \(\eta\) use at most one \(H\). For the full marks the degree-five interpolant \(p_h\) has bound \((7,0,2)\), since its cardinals have bound \((1,0,0)\) and \(H\) has \((6,0,2)\). The two quadratics from \(\mathcal J(x^k p_h)\) have \((13,11+k,6)\), counting \(\eta\) as a head of degree one. In the coefficient of \(\eta^j\) the last bound decreases by \(j\); homogeneous substitution multiplies it by \((-B_0')^jT_0^{2-j}\). This gives \(M,N\). The analogous affine substitution gives the last two rows, since the scalar minor uses two multiplied head columns, and the masked-diagonal determinant uses either two proper head columns and a marked primitive or three proper head columns and no primitive. These calculations do not use cancellation modulo any prime.

Consequently the first cuts \(L-1,R_4\) have cleared bidegrees at most \((45,1),(136,3)\). The remaining equations have bidegrees bounded by \((441,11)\) for no completion and \((539,15)\) for masked completion.

## 3. From bidegrees to a squarefree univariate degree

The affine node variety is finite over the \(\theta\)-line because each root equation is monic up to a fixed nonzero constant. Every nonempty irreducible component has dimension one: finiteness gives dimension at most one and five equations in six variables give dimension at least one. Let \(X\) be the reduced projective closure of the node components meeting \(G\ne0\). The five equations have total degree at most seven, and hence \(\deg X\le7^5\) by affine Bézout. The head space is \(\mathbb P^3\) compactifying the three affine coordinates.

The affine first cut \(L=1\) is proper on every node component times the full head space. Over \(G\ne0\), its projection lands exactly where at least one coefficient of \(L\) is nonzero; there it is locally an affine plane bundle. Each component meeting the working open thus dominates its node component. The affine second cut \(R_4=0\) is proper on every such component. Indeed over the function field of that node component take the same \(6709\)-adic place, where a coefficient of \(L\) is a unit. Solve \(L=1\) using that coefficient. The reduced \(R_4\) is not zero on the residue plane: the fixed-completion checks give full degree two even on the line \(F(r-d)=1\). This certifies nonvanishing on the characteristic-zero affine plane over that component. Components lying entirely on removed boundaries can be discarded before each cut.

Let \(x,y\) denote the hyperplane classes on \(X,\mathbb P^3\). In the embedding by \(\mathcal O(D,H)\), the degree after the first two cuts, keeping only the components meeting the affine open, is at most the intersection number
\[
 \int_{X\times\mathbb P^3}(45x+y)(136x+3y)(Dx+Hy)^2
      = (271H^2+6DH)\deg X .
\tag{9}
\]
Here \(x^2=0\) and \(\int xy^3=\deg X\). For the upper bound, homogenize the equations to the stated bidegrees. The intersection cycle of the first cut bounds its reduced working components by an effective difference. Intersect the working components with the proper second cut; the degree of the discarded difference is nonnegative, as seen by a general section of the same second bidegree. This justifies (9) without assuming that the homogeneous cuts meet properly on discarded boundary components.

To bound the number of parameter values, homogenize the remaining equations to \((D,H)\), so they become hyperplane sections in this embedding. At each step retain separately all components already satisfying every remaining equation on the open. On each unfinished component meeting the open, at least one remaining polynomial is nonzero; a general linear combination works simultaneously on all unfinished components. Its proper hyperplane cut preserves degree counted with multiplicities, and discarding boundary components can only decrease it. After at most the dimension many such cuts, the retained and final valid components cover the solution set, with total degree at most (9). Each valid component has one value of \(\theta\), since the generic geometric fiber is empty. This proves a bound on the number of complex parameter values, not merely on isolated solutions in the larger coefficient space.

For the two systems the resulting bounds are \(1,040,302,879\) and \(1,840,114,395\). The complex parameter projections are finite and Galois stable over \(\mathbb Q\). Their squarefree vanishing polynomials, multiplied by the three explicit products and then made squarefree, give the claimed degree bound. Any actual real tableau supplies a solution of one system, hence the necessary polynomial vanishes. In particular once a parameter is known algebraic, the existence of a real solution of a polynomial system over its algebraic field implies a solution over its algebraic closure by the Nullstellensatz, imposing \(G\ne0\) by an inverse equation when needed. This does not require other actual tableau coefficients to be algebraic.

The new replay verifies the all-ones guard and the degree accounting, using two independent evaluations of the guard. The pinned packets supply the exact Gaussian coprimality and unit-ideal checks used in the proof. This is a written bound with exact arithmetic and unexpanded norms, not a Lean proof or an unrestricted increase in the stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
