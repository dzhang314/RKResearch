# A real twenty-stage DIRK tableau of order thirteen with an unmarked terminal stage

The [previous spectral realization](../dirk14-spectral-eleventh-and-full-size-eight-rank-fourteen/README.md) had order twelve. Its scalar data cannot reach thirteen by any reordering of the late stages. We construct new data for which the five terminal adjoint identities arising in the order-fourteen analysis hold, while all three prescribed forward primitives still fit the actual tableau. The resulting method has **ordinary order exactly thirteen**. It does not settle the real twenty-versus-twenty-one question at order fourteen.

## Change the terminal support, not just the late rows

Let \(V_k\) be the span of actual stage weight vectors through tree size \(k\). The previous support has sixteen distinct marked sites, three unmarked measured sites and one hidden coordinate \(h\). With \(c^3f\in V_7\), the weighted ranks of the known columns at sizes eleven and twelve are 18 and 19, respectively, on the nineteen weighted rows. For a hypothetical order-fourteen completion set
\[
 Y\coloneqq I-C,\qquad \ell\coloneqq\mathbf b^\top\operatorname{diag}(\mathbf f),
 \qquad d_j\coloneqq\mathbf b^\top Y^j A-\mathbf b^\top Y^{j+1}/(j+1). \tag{1}
\]
The order conditions force \(d_0=d_1=0\) and \(d_2=\gamma\ell\). Indeed \(d_2\) vanishes on \(V_{11}\), where \(\ell\) spans the weighted annihilator; the hidden coordinate is controlled by \(h\). A terminal nonzero mark at clock one would force \(\gamma=0\) from that column. Yet in the last weighted column \(i\) with \(y_i=1-c_i\ne0\), all later weighted abscissae have \(y=0\). The second full adjoint gives \(a_{ii}=y_i/2\) and hence \((d_2)_i=b_i y_i^3/6\ne0\). This is why the new terminal site is **measured and unmarked**.

Let \(L_j\) be the shifted Legendre polynomial of degree \(j\), and let \(s=.935870074254\ldots\) be the largest interior zero of
\[
                 T\coloneqq L_8-L_6.                                  \tag{2}
\]
The eight simple Gauss–Lobatto nodes include \(0,s,1\). These are now the three unmarked measured sites. The first nine physical rows use the single-supported-defect Lobatto inlet and its marked continuation as in the [five-site construction](../dirk14-five-site-spectral-inlet-real-order-twelve/README.md). On the first six stages the physical clocks are \(0,su,s(1-u),su,s,s\) with \(u=(5-\sqrt5)/10\). Stage two is the only zero output weight; \(\mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) is supported there and \(\mathbf f=A\mathbf h\). Among the first nine stages six are physically marked and weighted. All ten stages 10–19 are marked; stage 20 is the unmarked measured clock 1. There is no marked site at clock 1.

## Fit the forward and backward ends together

For the first nine rows use the spectral moment construction \(\nu K_s=\alpha\nu+\beta\nu X\) with its ninth clock \(-\alpha/\beta\). The derivation that this ensures genuine chronological compatibility at seven and eight is in the [tenth-stage proof](../dirk14-spectral-real-tenth-primitive-stage/README.md). The low equations on the three prefix-nine null inputs and their desired extensions are as in the [eleventh-stage proof](../dirk14-spectral-eleventh-and-full-size-eight-rank-fourteen/README.md): the inputs are \(E_j=P_j(c)+f(c-s)c^j+a_jh,\ j=0,1,2\); their images have the form
\[
          W_j= \big(JP_j-\chi JP_j(s)\big)(c)+f B_j(c)+a'_j h,\qquad
          \chi\coloneqq\frac{L_6+L_7}{L_6(s)+L_7(s)},                 \tag{3}
\]
with \(B_j\) of degree at most four and \(J\) integration from zero. The scalar part agrees with \(JP_j\) in its moments through five. At ten the desired triple must be a multiple of the actual input triple; at eleven it must be in the span of the first two such triples. Starting at twelve they are independent. These are physical lower-triangular constraints.

As before the sixteen marked sites are the simple roots of \(G=F^2+SFL-\kappa TL^2\), with \(f=F/L,\ b=\kappa L/(fG')\) there. At the five unused roots \(\zeta\) of \(T\) prescribe \(F(\zeta)=-1/H(\zeta)\), where \(H(\zeta)=\int_0^1 T(x)/(x-\zeta)\,dx\). Interpolating the six early marks and the tenth mark now leaves \([X^4]L\) free: there is no marked terminal value to fit. At the three measured sites use \(b=(H+1/F)/T'\). The [partial fraction and cardinal identities](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md) apply unchanged. Thus scalar quadrature is exact through degree thirteen and
\[
 \sum_i b_i f_i\,p(c_i)=0\ (p\in P_{10}),\quad
 \sum_i b_i f_i^2 p(c_i)=0\ (p\in P_7),\quad
 \sum_i b_i f_i^3p(c_i)=0\ (p\in P_2).                              \tag{4}
\]

The five complete adjoint identities we seek are
\[
  d_0=d_1=0,\qquad d_2=\gamma\ell,\qquad
           d_3,\ \ell A\ \in \operatorname{span}\{\ell,\ell Y\}.       \tag{5}
\]
On the last four sites \(y=1-c\), there are the terminal unmarked \(y=0\) and three nonzero marked sites. Let \(B\) be the cubic with \(B(0)=0\) interpolating their three values \(f_i\). The single terminal compatibility is particularly simple:
\[
       \frac{JB(y_i)}{f_i}\ \text{is affine in }y_i
                    \quad (i=17,18,19).                              \tag{6}
\]
Indeed on these four sites the unweighted coefficients of \(\ell\) equal \(B(y)\), a combination of \(y,y^2,y^3\). The lower three scalar adjoints fix the normalized target for \(y^k\) at column \(i\) as \(y_i^{k+1}/(k+1)\) for \(k=0,1\), and \(y_i^3/3+\gamma f_i\) for \(k=2\); the target for \(k=3\) is \(y_i^4/4+f_i(a+by_i)\). Their combination for \(B\) is therefore \(JB(y_i)\) plus \(f_i\) times an affine polynomial. Thus its required \(\ell A\) target can be affine times \(f_i\) exactly when (6) holds. At nineteen \(\gamma=y_{19}^3/(6f_{19})\). The two free affine fits in (5) are fixed on 18–19. At 17 the four scalar target values already determine four taps by the nonsingular Vandermonde matrix; (6) ensures that the remaining marked target is then correct. This explains both necessity and sufficiency of the single symmetric scalar equation on these four sites. The later five-row solve is nonsingular as well.

The exact real existence calculation has fourteen variables: \(\alpha,\beta,c_{10},t,c_{11},[X^4]L/10^6\), and the eight remaining marked roots. Its equations are the two rank-one minors at ten, the physical tenth mark, the scalar-root and rank-two equations at eleven, eight physical root equations, and (6). The near center starts at \((-.0574170064,-.0483022727,.2901526381,3.5025665723,-.4250758597,-.9328732625)\). At the refined center the Jacobian determinant lies in \((-7.949,-7.947)\cdot10^{-63}\). On the radius-\(10^{-185}\) box the preconditioned center displacement is \(<1.03\cdot10^{-242}\), the derivative infinity norm \(<2.019\cdot10^{-154}\). Every division and square root is regular there. The contraction theorem supplies a real zero. Distinctness gives all sixteen simple roots of the degree-sixteen \(G\). The smallest pairwise clock gap is \(>.02459\); the smallest individual \(|b_i f_i|\) at those sites is \(>5.248\cdot10^{-13}\). There are fourteen positive and five negative weights, plus the hidden zero.

## Complete the physical tableau

Construct the actual rows for (3) on the nine earlier inputs and three newer inputs, using only the available columns as described above. As in the predecessor, the known action gives
\[
 V_6=P_5+fP_1+\langle h\rangle,\qquad
 V_7=P_6+fP_3+\langle h\rangle,\qquad
 V_8=P_7+fP_4+\langle h\rangle.                                      \tag{7}
\]
In particular the genuine cubic correction at seven is nonzero, and multiplication by \(c\) then supplies \(c^4 f\) at eight. Products through this grade cannot contain two \(f\)'s; (3) covers the remaining extensions. The first 9,12,14 physical coordinates, respectively, give nonsingular minors of these bases.

Use the last two, three and five rows in turn to enforce (5) exactly. The penultimate value fixes \(\gamma\in(37.3991,37.3992)\). The triangular compatibility in the last four columns is (6). These adjustments preserve \(A|_{V_7}\): (3) supplies exactly the scalar moments needed through degree five, and all the marked evaluations vanish on the corresponding inputs and outputs by (4); the same is true on the nine older inputs by their known action. Solving the independent row systems therefore makes zero change to those column images. Next, while preserving all five complete rows, enforce
\[
          d_4|_{V_8}=(\ell YA)|_{V_8}=0.                               \tag{8}
\]
This uses seven final physical rows and the first fourteen coordinate columns. The first available row is stage fourteen, hence the correction is lower triangular. These two rows already annihilated \(V_7\), so this correction again preserves \(A|_{V_7}\) and (7). The original low action also gives \(d_5|_{V_7}=(\ell Y^2A)|_{V_7}=0\) directly from (3)–(4). All the solves and retained identities are replayed on the completed tableau.

## Why all order-thirteen conditions follow

The scalar polynomial of each stage column through size seven is its exact continuous weight. In a product of such columns the \(h\) terms are invisible to the output. A term involving \(f\) uses at least four grades (grade is tree size minus one); \(cf,c^2f,c^3f\) cost at least five, six, six, respectively, and those maximal clock powers are available from (7). Thus at total grade at most thirteen the nonconstant marked terms need at most \(fP_{10},f^2P_7,f^3P_1\). All vanish under \(\mathbf b^\top\) by (4).

First prove \(\ell V_{10}=0,\ (\ell Y)V_9=0\). If every child has size at most six, apply the preceding product count including the extra marked factor; \(fY\) has grade at most five. Otherwise there is a single large child. For \(\ell\), at most two side-leaf grades remain. Expand the side factor in powers of \(Y\); its degree is at most two. Transfer it across \(A\) using \(\ell A\) from (5) on size at most nine, \(\ell YA\) on size at most eight, or \(\ell Y^2A\) on size at most seven. The latter two vanish. The first is a combination of the two marked statements on a strictly smaller tree. For \(\ell Y\), a large child leaves at most one side-leaf grade, so only the latter two transfers occur. This proves the pair by induction.

Finally induct on \(t\) for the scalar moments \(\mathbf b^\top Y^j\boldsymbol\Phi_t(A)\), with \(|t|+j\le13\). Small-child products use the exact scalar quadrature and (4). If there is a child \(v\) of size at least seven, the total side grade \(k\) satisfies \(j+k\le5\). The scalar side factors are constants times \(c^k\). A marked correction can appear only for \(k\ge4\), leaving either \(\ell A\) on a child of size at most eight or \(\ell YA\) on a child of size at most seven after expansion; both contributions vanish. Expand the remaining scalar test in powers \(Y^i,\ i\le5\). Transfers at \(i=0,1\) are exact by (5); the error at \(i=2,3\) vanishes by the preceding marked statements on child sizes at most ten and nine, respectively. At \(i=4,5\) use (8) on size at most eight or \(d_5|_{V_7}=0\). The transferred continuous identity is integration in the opposite order. This proves the exact scalar moments, and \(j=0\) gives all original order conditions.

The program also checks every one of the 20,299 individual rooted trees through size thirteen. The maximum absolute defect enclosure is \(<1.037\cdot10^{-137}\); this is an independent check, not the reason equality holds. A simple size-fourteen counterexample has six leaf children and one child which is itself a six-leaf star. Its defect is
\[
          \mathbf b^\top C^6 A\mathbf c^{\odot6}-1/98
                     \in(-3.23478,-3.23477)\cdot10^{-8}.             \tag{9}
\]
In particular the example has exactly order thirteen. In (3), \(\chi\) preserves scalar tests only through degree five; (9) detects the first unpreserved one. Progress to fourteen requires changing the low-action construction too, not just the last seven rows.

Run `python -B replay.py` with python-flint and the hash-pinned predecessors alongside, or set `RK_RESEARCH_DIR` to their common parent. `utable.tableau()` exports \(\mathbf c,\mathbf b,\mathbf f,\mathbf h,A\) first. This is an exact real construction checked by rational/interval arithmetic, not a Lean-native result.
