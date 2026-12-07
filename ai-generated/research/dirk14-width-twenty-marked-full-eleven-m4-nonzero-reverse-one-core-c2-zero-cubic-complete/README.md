# Full-eleven M4 one-axis C(2) zero pools: complete exclusion of the six-live cubic bank

**Theorem.** There is no real ordinary lower-triangular width-twenty order-fourteen Runge--Kutta tableau in the original rank tuple
\[
                   (e_6,e_7,e_8,e_9,e_{10},e_{11})
                                  =(13,15,16,17,19,20)
\]
with \(C(2)\), one-dimensional reverse invariant core, and every numerical pool of the true reverse head \(q\) zero. This excludes the entire stated one-core \(C(2)\) zero-pool chart, regardless of whether \(U_f\subset F_5\).

The [strict-sixth uninterrupted theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-c2-zero-cubic-strict-sixth-uninterrupted/README.md) and [clean-sixth exclusion](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-c2-zero-cubic-clean-sixth-exclusion/README.md) leave precisely an uninterrupted projected prefix containing all six head-live proper grid labels. Here a transpose integrated-cardinal identity reduces its six-role marked equations to a two-parameter moment recurrence on the first five labels. The exact fixed-degree resultant and interpolation compatibility exclude all regular and resonant cases, using just six choices of the last proper grid label at each split place.

## 1. Six-node marked equations as adjoint primitive equations

Use the actual projected cubic scalar/marked bank of the preceding proofs. In the causal numerical array \(T\) with base vector \(\boldsymbol\beta\) normalized to zero or one and escaping head \(\mathbf g\),
\[
 \begin{gathered}
 T(\boldsymbol\beta p)-\boldsymbol\beta Jp\in\mathbf g\mathcal P_3(C)
                      \quad(\deg p\le6),\qquad
                     Jp(x)=\int_0^x p(t)\,dt,\\
 T\mathbf g,\ T(C\mathbf g),\ T(C^2\mathbf g)
                                      \in\mathbf g\mathcal P_3(C).
 \end{gathered}
\tag{1}
\]
The actual pure grade premises in those proofs pay (1) even with missing forward refund. The only nonterminal base-live clocks are zero and the six fixed proper roots of the normalized shifted-Legendre derivative \(D_6\), all of which occur. The literal origin is zero-head, base one. The preceding strict-sixth result excludes any nonzero head on a zero-base row or an unequal pair of head values at the same base-live clock before the sixth distinct proper debut. The sixth row itself is a fresh proper base-live clock, so this also holds through that row. All six heads there are nonzero, by the clean-sixth exclusion and the earlier first-five cardinal argument.

Write the chronological six distinct proper grid values as \(g_1,\ldots,g_5,e\), where \(e=g_6\). Use the original unscaled fixed positive grid values, since all equations below are homogeneous in a common clock scaling. Denote their six nonzero head values by \(h_i\), including \(h_6\) at \(e\), and set \(w_i=1/h_i\). These are genuine real nonzero reciprocals. Let
\[
 J_{ij}\coloneqq \int_0^{g_i}\!
             \frac{x\prod_{k\le6,k\ne j}(x-g_k)}
                        {g_j\prod_{k\le6,k\ne j}(g_j-g_k)}\,dx ,
 \qquad D_i\coloneqq\prod_{j\le6,j\ne i}(g_i-g_j).
\tag{2}
\]
The fixed \(6\)-by-\(6\) matrix \(J_{ij}\) represents scalar integration on polynomials of degree at most six with zero constant, evaluated on the six proper grid labels (its cardinal interpolation includes the origin). In matrix formulas write \(J\) for this matrix and \(C=\operatorname{diag}(g_1,\ldots,g_6)\) for the corresponding restricted clock multiplication.

For each of the three marked inputs \(C^\ell\mathbf g,\ \ell=0,1,2\), its entire numerical input through the sixth row is \(\boldsymbol\beta P_\ell(\mathbf c)\), where \(P_\ell\) has degree at most six, zero constant, and \(P_\ell(g_i)=g_i^\ell h_i\). Zero-base rows have zero head, and all base-live copies at equal clocks have equal head by the actual chronology. Comparing their true marked and scalar advances via (1) shows the normalized primitive values
\[
 w_i\sum_j J_{ij}g_j^\ell h_j,\qquad i=1,\ldots,6,
\]
fit a scalar polynomial of degree at most three. The two linear evaluations of these six values with coefficients \(1/D_i\) and \(g_i/D_i\) annihilate every degree-at-most-three polynomial (highest degree-five divided differences).

Put \(r_i=w_i/D_i\). All six \(r_i\ne0\). For each \(s=0,1\), applying those two linear evaluations and varying \(\ell=0,1,2\) gives
\[
       \sum_{j=1}^6 g_j^\ell h_j
                      \left(\sum_{i=1}^6 g_i^s r_iJ_{ij}\right)=0.
\tag{3}
\]
On six distinct nodes the orthogonal kernel of the three monomial rows of degrees zero, one, two is spanned by the vectors \(g_j^k/D_j\), \(k=0,1,2\), by the same highest divided difference. Thus there are scalar polynomials \(P_0^*,P_1^*\) of degree at most two such that (3) is exactly
\[
                  J^{\mathsf T}\mathbf r=P_0^*(C)\mathbf r,\qquad
                  J^{\mathsf T}C\mathbf r=P_1^*(C)\mathbf r .
\tag{4}
\]
Here we used \(h_j=1/w_j\), so the inner term of (3) equals \(w_jP_s^*(g_j)/D_j=r_jP_s^*(g_j)\). This is a necessary adjoint identity in a fixed scalar interpolation matrix, not an assumption about a Runge--Kutta tableau with these six stages.

The earlier nodal scalar polynomial
\[
                             p_5(x)=x\prod_{i=1}^5(x-g_i)
\]
has zero numerical input on the entire prefix through the fifth proper base-live debut. Its normalized primitive values on the first five labels fit degree three by (1). Their highest degree-four divided difference is zero, with coefficients \(1/\prod_{j\le5,j\ne i}(g_i-g_j)=(g_i-e)/D_i\). Define \(\mathbf r'=(C-eI)\mathbf r\). Its sixth component is zero and its other five components are nonzero. The nodal constraint is exactly
\[
                       (\mathbf r')^{\mathsf T}Jp_5(\mathbf g_{\rm clocks})=0,
\]
where the argument means the fixed six scalar node values. The polynomial \(p_5\) is anchored of degree six, so \(J\) represents its primitive exactly on the six nodes. Evaluating (4) in this pairing, \(p_5(g_i)=0\) for \(i\le5\), \(p_5(e)\ne0\), \(r_6\ne0\), yields
\[
                             P_1^*(e)=eP_0^*(e).
\]
Consequently \(P_1^*(x)-eP_0^*(x)=(x-e)(a+b x)\) for real scalars \(a,b\). Subtract \(e\) times the first identity (4) from the second and obtain
\[
                                J^{\mathsf T}\mathbf r'
                                      =(aI+bC)\mathbf r'.
\tag{5}
\]

## 2. Two exact hull moments and the resonant cases

Let \(m_k=\sum_{i\le5}r'_i g_i^k\). Applying (5) to each anchored monomial \(x^k\), \(k=1,\ldots,6\), yields
\[
                      \left(\frac1{k+1}-b\right)m_{k+1}=a\,m_k .
\tag{6}
\]
Let \(V(x)=\prod_{i=1}^5(x-g_i)=\sum_{i=0}^5 v_i x^i\), with \(v_5=1\). These five nodes are distinct positive real values, so every elementary symmetric coefficient \(v_i\ne0\). The actual moment sequence obeys
\[
                  \sum_{i=0}^5 v_i m_{1+i}=0,\qquad
                             \sum_{i=0}^5 v_i m_{2+i}=0
\tag{7}
\]
by evaluating \(xV(x)\) and \(x^2V(x)\) on the five support labels. Also \(m_1,\ldots,m_5\) cannot all vanish by the invertible Vandermonde system at nonzero grid labels and the nonzero vector \(\mathbf r'\).

First \(a\ne0\). Otherwise (6) forces all of \(m_2,\ldots,m_7\) to vanish except at most one, as the six possible numbers \(1/2,\ldots,1/7\) are distinct. The second hull equation (7) has all coefficients nonzero, so also that possible remaining moment is zero. Then \(m_2,\ldots,m_6=0\) forces \(\mathbf r'=0\) by the Vandermonde on the five distinct nonzero labels, contradiction.

If \(b=1/j\) for some \(j=2,\ldots,7\), the step \(k=j-1\) in (6) forces \(m_{j-1}=0\), and backwards iteration gives \(m_1,\ldots,m_{j-1}=0\). If \(j=6,7\) this already contradicts the first-five Vandermonde. If \(2\le j\le5\), the moment \(m_j\ne0\): otherwise all subsequent moments through \(m_7\) would vanish by the nonresonant steps after \(j\). Normalize \(m_j=1\) by common nonzero scaling and use (6) for \(k=j,\ldots,6\) to compute the remaining moments as fixed powers of \(a\) times products of nonzero rational constants. The two hull equations (7) now give two univariate polynomials in \(a\), of degrees at most \(6-j,7-j\), respectively. The exact replay verifies they have these full degrees and gcd one at both split places for each role of \(e\) and each \(j=2,3,4,5\). The coefficient-field lifting in §5 excludes every resonant case, without any division by \(1-jb\).

## 3. Nonresonant resultant and exact cofactor recovery

Thus assume \(b\ne1/j\) for each \(j=2,\ldots,7\). Since \(a\ne0\), recurrence (6) makes all \(m_1,\ldots,m_7\) nonzero from the nonzero initial moments. Normalize \(m_1=1\). Then
\[
                  m_k=\frac{k!\,a^{\,k-1}}
                                     {\prod_{j=2}^k(1-jb)}
                                     \qquad(1\le k\le7).
\]
Clearing the legitimate denominators of the first and second hull equations (7), and an extra nonzero \(a\) in the second, gives two fixed polynomials in indeterminates \(X,Y\) (the values \(X=a,Y=b\)):
\[
 \begin{split}
 H_1(X,Y)&=\sum_{i=0}^5 v_i(i+1)!X^i
                                 \prod_{j=i+2}^{6}(1-jY),\\
 H_2(X,Y)&=\sum_{i=0}^5 v_i(i+2)!X^i
                                 \prod_{j=i+3}^{7}(1-jY).
 \end{split}
\tag{8}
\]
They have degree five in \(X\), with fixed nonzero leading coefficients \(6!,7!\), and each coefficient of \(X^i\) has degree at most \(5-i\) in \(Y\). Both vanish at the actual \((a,b)\).

Let \(R(Y)\) denote the fixed degree-five Sylvester determinant of these two polynomials in \(X\). Its degree is at most twenty-five by the coefficient bounds; in fact at most twenty. To see the exact reduction, substitute \(X=YZ\) and normalize each polynomial by \(Y^{-5}\). They are then polynomials in \(Z\) with coefficients in the polynomial ring in \(1/Y\). At \(1/Y=0\) their leading homogeneous forms are proportional to the same polynomial \(V(-Z)\), since
\[
  (i+1)!\prod_{j=i+2}^6 j=6!,\qquad
  (i+2)!\prod_{j=i+3}^7 j=7!
\]
for every \(i\). Their fixed ten-by-ten Sylvester matrix at \(1/Y=0\) therefore has rank at most five (both groups of rows are shifts of the same degree-five polynomial). Over the polynomial ring near \(1/Y=0\) its determinant is divisible by \((1/Y)^5\): constant row operations make at least five rows vanish at zero. The variable change and scalings give
\[
 R(Y)=Y^{25}\operatorname{Res}_Z\bigl(Y^{-5}H_1(YZ,Y),
                                             Y^{-5}H_2(YZ,Y)\bigr).
\]
Hence \(\deg R\le20\), proved before reducing at a prime.

There are also exact finite factors. At \(Y=1/j\), \(j=3,4,5,6\), the polynomial \(H_1\) is divisible by \(X^{j-1}\), and \(H_2\) by \(X^{j-2}\), by their respective displayed coefficient products in (8). Thus all rows of their evaluated Sylvester matrix are divisible, as polynomials in \(X\), by \(X^{j-2}\); the matrix has rank at most \(10-(j-2)\) because those low coefficient columns vanish. The same determinant nullity argument over the coefficient field at \(Y=1/j\) gives multiplicity at least \(j-2\) of the factor \(1-jY\). The four values are distinct. It follows that the exact quotient
\[
                  R_*(Y)\coloneqq
                    R(Y)\Big/\prod_{j=3}^{6}(1-jY)^{\,j-2}
\tag{9}
\]
has degree at most ten. Its removed factors are all nonzero at the nonresonant \(b\). The replay checks the exact original full degree twenty and exact quotient full degree ten at the selected split places, for every role of the sixth label \(e\).

For exact recovery of \(a\) from \(b\), form the eight shifted polynomial rows \(X^kH_j(X,Y)\), \(k=0,1,2,3,\ j=1,2\), in the nine columns of powers \(1,X,\ldots,X^8\). Delete the two low columns to obtain an eight-by-seven high coefficient matrix. Its alternating seven-by-seven maximal row-deletion minors \(c_i(Y)\) give an eight-vector in its left kernel by deterministic Laplace expansion. Thus their linear combination of the full shifted polynomials is a polynomial of degree at most one in \(X\):
\[
                    U(Y)X+W(Y)=
                         \sum_{i=1}^8 c_i(Y)\,(\text{shifted }H\text{ row})_i .
\tag{10}
\]
This identity, including its coefficient polynomials \(U,W\), is exact and contains no inversions. The replay checks \(\gcd(R_*,U)=1\) and also \(\gcd(R_*,1-jY)=1\) for \(j=2,\ldots,7\) at both split places, all six roles. Since the actual common zero of \(H_1,H_2\) has \(R_*(b)=0\), we may recover
\[
                                    a=-W(b)/U(b).
\tag{11}
\]
The precise unit guards for this recovery are part of the lifting below. In particular this is not an assumption about a generic nonsingular subresultant branch.

## 4. Remaining quadratic interpolation compatibility of the six-node adjoint

For any proposed nonresonant \(b\) satisfying (9)–(11), its first five moments \(m_1=1,m_2,\ldots,m_5\) are now determined by (6). The five actual components \(r'_i\) are recovered by the fixed anchored cardinal moment inverse: if \(L_i^{(5)}(x)=x\prod_{j\le5,j\ne i}(x-g_j)/(g_i\prod_{j\le5,j\ne i}(g_i-g_j))\), then
\[
              r'_i=\sum_{k=1}^5 [x^k]L_i^{(5)}(x)\,m_k ,
                         \qquad r_i=r'_i/(g_i-e)
                                  \quad(i\le5).
\tag{12}
\]
These follow by pairing the actual anchored cardinal with the five-node moment row. All \(g_i-e\) are nonzero. The sixth value \(r_6\) remains an unknown real scalar. Equation (4) requires the five numbers
\[
             \frac{L_i+r_6 J_{6i}}{r_i},\qquad
                       L_i=\sum_{j=1}^5 J_{ji}r_j,\quad i\le5,
\tag{13}
\]
to fit the quadratic \(P_0^*\) on the first five grid labels. Denote by \(\lambda_i^{(d)}\), \(d=4,5\), the fixed coefficients of the value at \(g_d\) minus degree-two extrapolation from \(g_1,g_2,g_3\). Clearing the legitimate true nonzero product of the five \(r_i\) in the comparison for (13) gives
\[
 \begin{split}
                       A_d+r_6 B_d&=0,\qquad d=4,5,\\
 A_d&=\sum_{i\le5}\lambda_i^{(d)}L_i
                              \prod_{k\le5,k\ne i}r_k,\qquad
 B_d=\sum_{i\le5}\lambda_i^{(d)}J_{6i}
                              \prod_{k\le5,k\ne i}r_k.
 \end{split}
\tag{14}
\]
In particular the necessary exact compatibility is
\[
                                   A_4B_5-A_5B_4=0 .
\tag{15}
\]
This eliminates \(r_6\) without any premise that one of the coefficients \(B_d\) is nonzero.

The replay works modulo \(R_*(Y)\) in each prime field. By the tested coprimality of \(U\) and \(1-jY\), it can reconstruct \(a=-W/U\) and \(m_1,\ldots,m_5\) by (6) in that finite quotient algebra, then the \(r_i\) by (12), and the polynomial residue of (15). It verifies the gcd of this residue and \(R_*\) is one for every sixth-label role, at each split prime. There is no need for \(R_*\) to split into linear factors or even be squarefree in the finite field, since the checked coprimalities give the required inverse elements and root exclusions. This proves the nonresonant incompatibility using only five-node moments and the true six-node quadratic comparison.

## 5. Exact coefficient-field lifting and full dispatch

The replay is standard-library modular polynomial arithmetic. It checks primality of 202751 and 202987, both splitting \(D_6\) into six distinct nonzero roots, none equal to one, and treats each of the six possible choices of \(e\) as the sixth proper grid label. The other five labels can be taken in any fixed order: the moment polynomials, nodal equation and requirement that five values interpolate a quadratic are invariant under reordering those five labels. All six fixed roots in characteristic zero lie in the splitting field of \(D_6\). Its leading coefficient 429 is a unit at these two places, so those roots are integral and reduce distinctly to the checked field roots. Any actual choice of \(e\) thus reduces to a checked role. All fixed cardinal, interpolation and integer division denominators used above are tested units.

For the resonant branch, the two polynomials in \(a\) of §2 have their full upper-bound degrees and leading coefficients units at a selected place, as verified by replay. A hypothetical common real root \(a\) is algebraic and integral at an extending place and must reduce to a common root in the checked residue field extension, impossible by gcd one.

For the nonresonant branch, the fixed resultant and exact refunds (9), with unit leading divisors and full degree ten in the replay, give true degree ten and leading-unit \(R_*\). A hypothetical \(b\) is algebraic and integral in an extending place. The tested gcds ensure \(U(b)\) and all \(1-jb,\ 2\le j\le7\), are units there, because none can reduce to zero at a root of the reduced \(R_*\). Thus (11) recovers an integral \(a\), and the normalized moments and the five \(r_i\) in (12) are integral at that place. The compatibility (15) was formed by clearing the *actual* nonzero \(r_i\) and eliminating \(r_6\); its reduction requires no inversion of those \(r_i\), which might reduce to zero, and no assumption that \(r_6\) is integral. All determinant coefficients and linear cofactor constructions (8)–(10) commute with reduction. Evaluating the reduced quotient-algebra reconstruction at the reduced \(b\) gives the reduction of (15), which cannot vanish by the final gcd-one calculation. This contradicts the supposed characteristic-zero solution without any reduction of arbitrary original tableau entries.

Therefore no six-live uninterrupted projected cubic bank in the stated chart exists. The previously pinned exact chronology and clean-sixth exclusion exhausted every other configuration of the first six distinct proper base-live debuts. Together they prove the stated complete real one-core \(C(2)\) zero-pool exclusion for this original rank tuple. The proof does not require full refund \(U_f\subset F_5\). Live numerical pools, different reverse cores, different original rank tuples and the unrestricted stage interval remain separate in this packet. No native Lean theorem is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
