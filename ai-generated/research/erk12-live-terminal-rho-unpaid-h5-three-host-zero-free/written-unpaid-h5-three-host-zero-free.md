# One 8-by-8 zero-free gate for the normalized live terminal contact

**Scope.** Use only the outstanding real distinct normalized live \((c_{18},c_{19})=(\rho,1)\), \(\rho=1/2\), regular \(d\ne0\) branch of the fixed 20→13 fold with original forward prefix, literal contacts and truthful actual suffix through size five. We do not assume an \(h_5\) primitive moment or infer anything about any other placement/collision, dead contact or unrestricted stage count. The accepted singular receipt has already dealt with \(d=0\). The accepted negative padded \(e,g\) resultant and the additive sole-path cut give \(e\ne0,\ g_s\ne0\) on any remaining genuine candidate. That last implication uses the true \(h_4\) first and \(h_3\) sole-path reads, not a terminal-weight guess.

## Exact three-polynomial projection

Keep the paid notation \(d=F_1-uF_0,\ S=F_2-uF_1,\ W=G_1-uG_0,\ L_i=M_{i+1}-uM_i\), \(g=F_0G_1-F_1G_0,\ t=(u-\rho)g,\ e=\Xi_3=\int\Omega J^2h_3\), where \(\Omega=T(X)(X-\rho)(X-\gamma)\). Scalar quadrature gives \(P=d^2L_2-d(S+W)L_1+SWL_0=0\). The true \(h_3\) sole-path double host gives
\[
 Q_\Omega=dt+e K_1=0,\qquad K_1=dL_1-WL_0.
\]
The polynomial identity
\[
 eP+S Q_\Omega=d U_\Omega,\qquad
 U_\Omega=St+eK_2,\quad K_2=dL_2-WL_1
\]
pays \(U_\Omega=0\) on the actual \(d\ne0\) locus without division by a polynomial evaluated at an exceptional root. Both \(Q_\Omega,U_\Omega\) have bidegree at most \((3,2)\) in \((p,u)\), since \(K_i\) are of bidegree at most \((2,2)\), \(e\) consists of a fixed affine \(p\) pair and \(t\) of bidegree at most \((2,1)\).

The second true \(H_2\) cubic-weight double host gives \((dL_1-W L_0)\mathcal C=0\); the nonzero \(g_s\) guard pays \(\mathcal C=0\). Put \(A_H=\int(X-u)R JH_2,\ B_H=\int X(X-u)R JH_2,\ \Xi_2=\int\Omega J^2H_2,\ \mathcal L_3=F_1-\rho F_0\). Then \(\mathcal C\) is the negative determinant with rows
\[
 (d,S,e),\quad (A_H,B_H,\Xi_2),\quad (L_0,L_1,\mathcal L_3).
\]
The \(p\)-slope of the first row is exactly minus the second (the literal source \(h_3=(X-p)H_2\)), so replace that first row by its exact \(p=0\) row to prove the bidegree at most \((1,2)\). Each of the two first columns is affine in \(u\) and the third is independent of \(u\); hence degree at most two in \(u\) on the full rows as well. The coefficient reader checks overlap of the primary affine row expression with the full variable-row expansion, including that all three explicitly computed formal \(p^2\) slots contain zero. Their exact zero values follow from the repeated-row identity just proved, never from interval overlap. No unproved high slots are truncated.

Let \(D_{\rm pr}(p)\) be the determinant of the three ascending \(u\)-coefficient rows of \(Q_\Omega,U_\Omega,\mathcal C\) (padded to degree two), and \(R_{\rm pr}(p)=\mathrm{Res}_{2,2;u}(Q_\Omega,\mathcal C)\) the conventional padded two-quadratic Sylvester determinant. Their \(p\)-degrees are at most \(3+3+1=7\) and \(2\cdot3+2\cdot1=8\), respectively; both arrays retain the full proved caps even on degree drops. Any actual finite \(u\) kills the first coefficient matrix against \((1,u,u^2)^{\mathsf T}\), and kills the padded Sylvester matrix against \((u^3,u^2,u,1)^{\mathsf T}\) in descending row convention. Thus the actual finite \(p\) would satisfy \(D_{\rm pr}(p)=R_{\rm pr}(p)=0\). No actual degree, common-root converse, leading coefficient or pair of weights is assumed.

## A small coefficient-only separation

In the monomial bases through degree seven, form the symmetric padded \(8\times8\) matrix of the polynomial
\[
 \frac{D_{\rm pr}(x)R_{\rm pr}(y)-D_{\rm pr}(y)R_{\rm pr}(x)}{x-y}.
\]
This is a polynomial of degree at most seven in each coordinate: for \(i>j\), the coefficient \(D_i R_j-D_j R_i\) multiplies \(\sum_{k=0}^{i-j-1}x^{i-1-k}y^{j+k}\); use the exact degree-eight pad \(D_8=0\). At a finite common root \(p\), evaluation at \(y=p\) is identically zero in \(x\), so the matrix kills the nonzero \((1,p,\ldots,p^7)^{\mathsf T}\). Full rank therefore rules out every such finite \(p\), with no scan or requirement of exact degree seven or eight. Singularity, or a pivot interval that cannot be separated, is not existence of a common finite root.

The checker uses directed dyadic fraction-free complete pivoting: choose a separated nonzero entry in the current block, swap its row and column into the first position, and replace each other row by the pivot times that row minus its first entry times the pivot row. The leading eliminated coordinates vanish by exact algebra; their interval checks are only consistency audits. Ordinary row/column permutations and the indicated row operations (pivot nonzero) are invertible; prior or trailing row normalizations are each multiplication by a **positive exact power of two**, with outward enclosure if truncating the interval lattice. No pivot is ever divided by. For a block of size \(n\ge2\), the unnormalized trailing block determinant is the permuted block determinant times the pivot to power \(n-2\); row and column swaps and this pivot sign power also recover the matrix sign when all blocks separate. Failure at any stage is explicitly unresolved. The rank proof does not require computing a resultant magnitude.

Use only the prior seven old moments and their fixed affine reads; the accepted \(e(p)\) pair is reused, with \(\Xi_2=-[p]e\) exactly by the literal \(h_3=(X-p)H_2\). No old root cover, point determinant, or weight calculation is rerun. If the common moment scale is \(b=3600\), the three quadratics scale by \(b^3\), \(D_{\rm pr}\) by \(b^9\), \(R_{\rm pr}\) by \(b^{12}\), and the Bezout matrix by the positive common factor \(b^{21}\). The determinant gate therefore certifies or fails exactly the specified necessary scalar test. Sign and rank are held computations; no result is asserted here.
