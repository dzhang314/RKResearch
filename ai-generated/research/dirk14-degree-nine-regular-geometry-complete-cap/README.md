# No fourth distinct site in the full order-nine polynomial-residual geometry

Let \(s\) be **any** of the six shifted Jacobi roots for weight \(X(1-X)\). Put \(j(X)=XJ_6(1-X)\), \(h(X)=XJ_5(1-X)\), and \(V=\langle h,j,Xj\rangle\), with the integer normalization used in the [positive twelve-row construction](../dirk14-degree-nine-twelve-real-rows-all-ninth-traces/README.md).

**Theorem.** There are no four distinct complex sites \(z_1,z_2,z_3,z_4\), all different from \(0,s\), and lower-triangular coefficients \(T\) such that the following holds for every \(p\in X(X-s)\mathbb C[X]_{\le5}\): its primitive at \(s\) and its four residuals
\[
 R(p)_i\coloneqq\int_0^{z_i}p(x)\,dx-\sum_{j\le i}T_{ij}p(z_j)                           \tag{1}
\]
are values of a **single** polynomial in \(V\) at the respective five sites. For three new sites, the intrinsic cubic condition has exactly **25 unordered triples over the algebraic closure**, in a single Galois orbit over \(\mathbb Q(s)\). This is not a count of 25 real tableaux. No colliding Jacobi site is suppressed.

For DIRK this rules out the regular, distinct-site continuation of the [Cauchy seed transfer](../dirk14-degree-nine-endpoint-seed-transfer/README.md) in the described disjoint degree-nine 14+6 construction. The transfer assumes the nine-row degree-four decoder, ranks and Cauchy identities stated there, and the nonzero two-amplitude determinant \(K\eta-g_3\kappa\) to infer the **full** polynomial condition from the named order-nine conditions. We do not infer that condition on the singular branch without a separate argument. The theorem changes no unrestricted stage bound and does not deny that the first **three** sites can work: a genuine full-ninth twelve-row realization is already verified.

## 1. New sites at another Jacobi zero are impossible even at the cubic step

Let \(B(X)\coloneqq X(X-s)\), \(N(X)\coloneqq\prod_{i=1}^3(X-z_i)\). On \(p=B N X^k\), \(0\le k\le2\), all taps in the first three suffix rows vanish. If one of the three abscissae is a different Jacobi zero \(a\), membership in \(V\) forces the primitive there to be \(h(a)/h(s)\) times its value at \(s\), regardless of either other abscissa. Write \(N=(X-a)L\). Testing the three powers against the three coefficients of \(L\) gives the homogeneous Hankel matrix
\[
 M_{uv}\coloneqq \int_0^a B(x)(x-a)x^{u+v}\,dx-
         \frac{h(a)}{h(s)}\int_0^s B(x)(x-a)x^{u+v}\,dx,\quad 0\le u,v\le2.               \tag{2}
\]
The verified isolating intervals for all six roots give \(|\det M|>7\cdot10^{-22}\) on **all 30 ordered pairs**. Hence \(L=0\), contradicting a monic cubic. This also excludes cases with two or three such zeros. The original sites 0 and \(s\) are excluded by the distinct-site hypothesis, not by division.

## 2. A necessary polynomial for every remaining node

Work over \(K=\mathbb Q(s)\). Define \(S(X)\coloneqq j(X)/B(X)\), the quintic with the five other Jacobi zeros, and
\[
 U_k(X)\coloneqq
 \frac{\int_0^X B(t)N(t)t^k\,dt-[h(X)/h(s)]\int_0^s B(t)N(t)t^k\,dt}{B(X)}
 \quad (0\le k\le2).                                                                    \tag{3}
\]
These are polynomials, since both old anchors kill the numerator, of degree at most six. Each is linear in the coefficients of \(N\). Away from the discarded collisions, the intrinsic cubic condition is exactly that \(U_k/S\) at its three roots be affine, for each \(k\). This is just the anchor interpolation in \(V\). It is equivalent to
\[
 [X^2]\bigl(U_k/S\bmod N\bigr)=0.                                                        \tag{4}
\]
Introduce a projective polynomial \(W\) of degree at most four. For a regular triple choose \(W=N^{-1}\bmod S\). The following are **seven bilinear equations**, four in the first group and three in the second:
\[
 [X^i](NW\bmod S)=0\ (1\le i\le4),\qquad
 [X^4](U_kW\bmod S)=0\ (0\le k\le2).                                                      \tag{5}
\]
To see the second equivalence, expand \(U_k/(NS)\) in simple partial fractions. It is \(O(X^{-2})\) at infinity. Thus its residues at the three roots of \(N\) sum to minus its residues at the five roots of \(S\). Lagrange interpolation identifies the respective sums, up to nonzero leading coefficients, with (4) and the second group of (5). We do **not** regard a projective solution with \(NW=0\bmod S\) as an actual regular triple.

Fix a proposed root \(z\) and substitute \(N=(X-z)L\) in (5), where \(L\) has three homogeneous coefficients and \(W\) five. Multiply each of the seven equations by each of the 15 monomials of degree four in the coefficients of \(L\). The target has 21 degree-five monomials in those coefficients, times five coordinates of \(W\). The resulting square coefficient matrix has size 105, with entries linear in \(z\). Write \(D(z)\) for its determinant. A nonzero projective solution evaluates the target monomials to a nonzero null vector. In particular every proper regular node satisfies \(D(z)=0\). Only this elementary implication is used: no black-box multivariate resultant sufficiency or Bezout root count is assumed.

## 3. Exactly remove the Jacobi boundary factor before using finite fields

For each monic cubic divisor \(N\) of \(S\), the three classes \(U_k\bmod N\) are linearly dependent. Here is an exact polynomial certificate for this identity. Normalize the sextic \(J_6\) to be monic, remove \(X-s\), then successively remove \(X-a\) and \(X-b\), with \(a\) and \(b\) two distinct remaining roots. The leftover cubic is \(N\). In the rational polynomial ring on \(s,a,b\) impose, in that order, their three monic equations of degrees 6, 5, 4. Reduce the three numerators of (3), multiplied by \(h(s)\), modulo \(N\). The determinant of their three coefficient rows has identically zero remainder in this tower, as verified by **exact rational polynomial division** in `boundary.py`. The factors \(h(s),B\) are invertible on the selected roots of \(N\), so this is precisely the asserted dependence for \(U_k\).

Choose nonzero \(H\) of degree at most two such that \([X^2](U_k H\bmod N)=0\) for all three rows. This is possible because the quotient pairing given by the leading coefficient is nondegenerate (on powers its anti-diagonal entries are 1 and entries below the relevant degree vanish). Now \(W=(S/N)H\) supplies a genuine projective **boundary** solution of (5). For each fixed root \(z\) of \(S\), six distinct choices of the other two roots give six distinct points \([L]\) and six nonzero target evaluations in the kernel at \(z\). They are linearly independent: a product of five linear forms separates any one of six distinct projective points \([L]\) from the other five, and a linear functional on its nonzero \(W\) can be chosen nonzero there. The rank deficiency is therefore at least six. The determinant of a matrix polynomial of rank deficiency six vanishes to order at least six, by a constant change of basis and multilinearity. This proves in characteristic zero that
\[
                          S^6\ \text{divides }D.                                         \tag{6}
\]
It would be invalid to infer (6) merely from a modular gcd. The 30 degrees removed represent projective boundary solutions, precisely the ones ruled out as geometric collisions in Section 1.

## 4. The remaining degree-75 polynomial is irreducible

The scale sextic is irreducible over \(\mathbb Q\), as checked by the Rabin irreducibility test modulo 31. At each of the following three primes the indicated residue of \(s\) is a *simple* sextic root, and all input denominators are units. The 105-degree determinant is evaluated at 106 distinct residues and interpolated exactly; its leading coefficient is nonzero. After division by \(S^6\) the polynomial is squarefree and relatively prime to \(S\). Its factor degrees, each independently checked by the finite-field irreducibility test, are:
| prime | residue of \(s\) | degrees |
|---:|---:|:---|
| 541 | 391 | 5, 5, 5, 9, 17, 17, 17 |
| 571 | 324 | 1, 2, 9, 11, 11, 11, 12, 18 |
| 577 | 549 | 1, 2, 72 |

Every factor degree over \(K\) must be a subset sum in each row. Indeed each simple residue root lifts to \(\mathbb Q_p\) by Hensel's lemma, giving an embedding of \(K\) with residue field \(\mathbb F_p\). After dividing by its unit leading coefficient, the quotient in (6) is monic and integral at that embedding; any monic factor is integral there and retains its degree on reduction. The intersection of the three sets of subset sums is exactly \(\{0,75\}\). Consequently \(D/S^6\) is an **irreducible degree-75 polynomial over \(K\)** and has simple roots, none Jacobi. This also confirms \(\deg D=105\) without any upper-bound assumption beyond linearity of its entries.

## 5. One verified real representative decides the fourth-site question

Each regular node is simple in \(D\), so the matrix kernel at that node is one-dimensional. Distinct projective pairs \(([L],[W])\) yield distinct projective evaluation covectors in bidegree \((5,1)\): if the \(L\)'s differ a degree-five form separates them; if only the \(W\)'s differ a linear form separates them. Hence a node belonging to a regular cubic determines **at most one** such cubic. The [actual twelve-row construction](../dirk14-degree-nine-twelve-real-rows-all-ninth-traces/README.md) gives one such triple. Every one of its three coordinates satisfies the degree-75 equation. The Galois group over \(K\) acts transitively on the 75 roots, so its conjugates supply every node and, by the uniqueness just proved, every possible regular triple. The 75 nodes are partitioned into 25 unordered triples.

For the real representative, the [fourth-clock calculation](../dirk14-degree-nine-full-ninth-triple-next-clock-cap/README.md) gives two necessary polynomials for a fourth distinct site, a quartic and quintic, with nonzero resultant. Their defining interpolation is algebraic in \(s\) and the triple, and is independent of its ordering: it uses the unique member of \(V\) fitting the prescribed values. Consequently that resultant remains nonzero under every field embedding. **No conjugate triple admits a fourth site.** This step already includes \(j(z_4)=0\). Irreducibility of the scale sextic transfers the argument to each of its six possible roots. The conclusion is purely about the full polynomial-residual geometry; it makes no claim that every 20-stage DIRK method, or even every singular Cauchy branch, has this geometry.

The replay cold-loads the prior real checks, performs the precise tower reduction and three modular determinant factorizations, and verifies all factor degrees. This is not a Lean formalization.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
