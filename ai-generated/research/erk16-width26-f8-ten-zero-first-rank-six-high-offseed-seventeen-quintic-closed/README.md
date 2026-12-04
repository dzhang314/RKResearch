# The last high-label offseed seventeen-seed quintic is impossible

The real explicit order-sixteen width-26 chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen quadratic seed clocks and an offseed component in \(E_8^\perp\) has **at most sixteen physical seed sites**. This uses the previous eighteen-site and larger exclusions; here we exclude the remaining seventeen-site case. The same new calculation also excludes the separate **lower-capacity \(q=1\)** quintic of the high-label seed-only eighteen-site chart. It leaves that chart's upper localized case and all other original ranks/support forms untouched.

The [four-clock closure](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-four-closed/README.md) and [visible closure](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-visible-closed/README.md) leave only the invisible quintic. Its five distinct individually living offseed sites include the literal unit terminal. All other offseed sites are genuine silent pure axes in \(F_5\), so the literal origin cannot be silent offseed. Its exact degree-at-most-three ordinary signed partner and genuine \(F_5\) seed lift are paid in that branch. Write \(J\) for the monic quintic, \(H\) for the live clock hull, and
\[
                         G\coloneqq JH/[X(X-1)] .
\tag{1}
\]
The zero anchor follows from the literal origin onseed (\(J(0)=0\)) or live offseed (\(H(0)=0\)); \(H(1)=0\) always. The exact ordinary moment through fifteen and the signed quadratic moment through thirteen imply
\[
                 \sum_{i\in L}b_iJ(c_i)R(c_i)=\int_0^1 JR
                              \quad(\deg R\le10),
\tag{2}
\]
where \(L\) denotes the five live offseed sites. On seed use \(b_iJ(c_i)=d_iP(c_i)\), \(\deg P\le3\), so the seed part vanishes when multiplied by \(R\). Thus \(G\) is of degree eight and orthogonal through degree five for \(X(1-X)\).

## 1. Literal seed origin is already ruled out by the three-port quartic pencil

Write \(J=XQ_4\). Let \(a,b\) be respectively the first and last physically living nonunit offseed clocks. The existing [invisible-profile proof](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-invisible-profile/README.md) gives the genuine left stops \(\int_0^a J=\int_0^a XJ=0\). The genuine right \((1-X)J\) stop at \(b\) uses scalar degree at most six, a signed partner of degree at most four with \(ND_5\subset D_6\), and the mask at the actual later unit terminal. This earns exactly
\[
               \int_0^a XQ_4=\int_0^a X^2Q_4
                       =\int_b^1 X(1-X)Q_4=0 .
\tag{3}
\]
The clocks \(a,b\) are distinct and neither is zero or one, by the already earned \(J,H\) coprimality and true live distinctness. The original hull has the factorization \(G=Q_4(X-a)(X-b)S\) with \(S\) monic quadratic. These are precisely the hypotheses of the [three-port endpoint quartic-pencil exclusion](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quintic-endpoints/README.md), Sections 1–4, where the eliminations use only (3) and the weighted orthogonality of this \(G\). This transfers the already checked exact arithmetic. Importantly, the right input is \((1-X)J\), not \((1-X)Q_4\); no numerical seed clock was divided out. A physically later repeated zero seed therefore does not affect the proof.

## 2. Literal live offseed origin pays a single quadratic left mask

The physical clock order on \(L\) is \(0,a,c,b,1\), with the three internal clocks distinct and outside \(\{0,1\}\); numerical monotonicity is not assumed. The ordinary stopped pair is
\[
                         \int_0^a XJ=0,\qquad
                         \int_b^1(1-X)J=0 .
\tag{4}
\]
The first follows from a genuine \(F_6\) seed lift of \(XJ\) and the quiet \(F_7\), and the second is the same true degree-six reflected test used in (3). Define
\[
                       M_i\coloneqq\int_0^1 J(X)H(X)/(X-c_i)\,dX .
\tag{5}
\]
By (2), \(M_i=b_i J(c_i)H'(c_i)\). We will not divide by \(M_i\) or require coprimality here.

Let \(\mathbf w\in F_5\) have seed trace \(J\) and put \(\mathbf f=J(\mathbf c)-\mathbf w\in E_5\), a true seed-zero vector with values \(J(c_i)\) at \(L\) because the living offseed sites are quiet at grade seven. For a polynomial \(R\) of degree at most two, the original left error on \(L\) is
\[
         {\cal L}_R(i)\coloneqq
         \sum_{\substack{k\in L\\k<i}}a_{ik}J(c_k)R(c_k)-\int_0^{c_i}JR .
\tag{6}
\]
It is the offsite restriction of a genuine \(F_8\) vector: the scalar forward error has input degree at most seven, \(A R(C)\mathbf w\in F_8\), and the \(A\)-advances of the silent axes in \(F_5\) vanish on \(L\) by the true \(F_6\) quietness. If \(\deg R\le1\), the same argument uses \(F_7\) and gives \({\cal L}_R=0\) there. Pair the weighted actual degree-two error with \(\mathbf f,C\mathbf f,C^2\mathbf f\in E_7\). The genuine order budget \(\mathbf b\odot F_8\subset E_7^\perp\) and the seed-zero input give
\[
                  \sum_{i\in L} b_iJ(c_i){\cal L}_R(i)c_i^j=0
                       \quad(0\le j\le2).
\tag{7}
\]
On five distinct clocks, the null space of these three evaluations consists of the profiles \((u+v c_i)/H'(c_i)\). This follows by taking the degree-four coefficient in Lagrange interpolation and comparing the two dimensions. The actual origin has zero left error, so \(M_i{\cal L}_R(i)=\lambda_R c_i\). This uses no actual offseed adjoint generator; the weighted error and the three pairings suffice.

At \(a\), the monic quadratic \(R=X^2\) masks the only earlier live clock zero. At \(c\), take the other monic quadratic \(R=X(X-a)\), masking clocks zero and \(a\). The two \(\lambda_R\) are equal because the masks differ by a degree-one polynomial whose true error vanishes. Thus
\[
                 \frac{M_a}{a}\int_0^a X^2J
                    =\frac{M_c}{c}\int_0^c X(X-a)J .
\tag{8}
\]
The denominators are nonzero by live distinctness, not by signed-weight or root assumptions.

This whole derivation applies equally to the [lower-capacity seed-only eighteen-site quintic](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quintic-endpoints/README.md): its literal live origin, five distinct clocks, full literal silent-axis kernel, true \(F_5\) seed lift, degree-three ordinary signed partner and stopped pair are already earned. Since \(E_8^\perp\) is seed-supported there, genuine \(F_7\) is quiet on all its living offseed sites. Nothing in (7) uses the existence or value of an offseed row in \(E_8^\perp\).

## 3. An exact elimination from (4) and (8)

Use the monic orthogonal polynomials \(p_6,p_7\) for \(X(1-X)\). The [singular Jacobi proof](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-invisible-jacobi-pivot/README.md) excludes \(p_7\mid G\) using (4) alone, and it proves that \(D\ne0\) on any candidate, where
\[
 D\coloneqq \frac{p_7(a)p_6(b)-p_7(b)p_6(a)}{b-a},\qquad
 B\coloneqq -p_7(a)p_7(b),\qquad
 A\coloneqq aD-p_6(a)p_7(b).
\tag{9}
\]
The first quotient in (9) is a polynomial, and on a candidate its numerical denominator is nonzero. The monic hull times \(D\) is
\[
                \widetilde G=(DX-A)p_7+Bp_6 .
\]
This is the unique nonsingular solution for its two known roots \(a,b\). Compute the exact polynomial quotient \(\widetilde Q=\widetilde G/[(X-a)(X-b)]\), of degree six in \(X\). Synthetic division by \(X-c\) gives the degree-five quotient \(\widetilde J\) and remainder \(T_0=\widetilde Q(c)\), all polynomial in \(a,b,c\). On a candidate \(T_0=0\) and \(\widetilde J=DJ\). Define
\[
                 T_{\rm l}=\frac{1}{a^2}\int_0^a X\widetilde J,\qquad
                 T_{\rm r}=\frac{1}{(1-b)^2}\int_b^1(1-X)\widetilde J .
\tag{10}
\]
Both are polynomials, by integrating monomials or scaling intervals. Define \(T_{\rm m}\) by (8), substituting \(\widetilde J\) and \(\widetilde M_i=DM_i\) and moving the left side to the right. The factors \(a,c\) naturally cancel with the left integrals, so this too is a polynomial. In computing the two \(\widetilde M_i\), use
\[
       \widetilde M_a=\int_0^1 X(X-1)(X-b)\widetilde Q,\qquad
       \widetilde M_c=\int_0^1 X(X-1)(X-a)(X-b)\widetilde J.
\]
These agree with their intended definitions on \(T_0=0\). The three equations in (4),(8) require \(T_{\rm l}=T_{\rm r}=T_{\rm m}=0\).

For \(c\)-resultants use the polynomials
\[
 R_0=\operatorname{Res}_c(T_0,T_{\rm l})/D^6,\quad
 R_1=\operatorname{Res}_c(T_0,T_{\rm r})/D^6,\quad
 R_2=\operatorname{Res}_c(T_{\rm l},T_{\rm r})/D^6,\quad
 R_3=\operatorname{Res}_c(T_0,T_{\rm m}).
\tag{11}
\]
The first three divisions are checked exactly over \(\mathbb Q\); \(D\ne0\) is the only removed factor. Use \(S_j=\operatorname{Res}_b(R_0,R_{j+1})\) for \(j=0,1,2\). A finite candidate forces all three \(S_j(a)\) to vanish, including any finite specialization with degenerating leading coefficients. The exact \(a,b\) bidegrees of \(R_0,R_1,R_2\) are \((60,30),(30,60),(49,49)\). For \(R_3\), the mask has \(a,b,c\) degree bounds \((14,13,12)\), and \(T_0\) has \((6,6,6)\). Sylvester homogeneity bounds \(\deg_b R_3\) by \(12\cdot6+6\cdot13=150\), and the modular calculation reaches that degree. Thus all \(b\)-degrees used in the reductions are preserved.

## 4. Pay the entire nuisance factor in characteristic zero

Fix any complex root \(a_0\) of \(p_7\); all seven are simple and real. Then \(D(a_0,b)\) is a nonzero constant times \(p_7(b)/(b-a_0)\), and \(\widetilde G(a_0,b)=D(a_0,b)(X-b)p_7(X)\). For generic \(b\), the six roots of \(\widetilde Q\) are the other six fixed roots of \(p_7\). The root-product formula for \(R_0\) at \(a=a_0\) gives
\[
                           R_0(a_0,b)=K_{a_0}D(a_0,b)^5
\tag{12}
\]
with \(K_{a_0}\ne0\): each factor in \(K_{a_0}\) is the normalized fixed left test (10) of a quintic selecting five of the other six roots, nonzero by the complete 42-test computation at the singular Jacobi pin. Formula (12) holds polynomially by the generic \(b\) identity. In particular \(R_0(a_0,b)\) still has \(b\)-degree 30 and precisely six roots \(b_0\), each of multiplicity five.

At each of these \((a_0,b_0)\), the polynomials \(D,A,B\) vanish. All coefficients in \(c\) of \(T_0,T_{\rm l},T_{\rm r}\) vanish to total order at least one in \(u=a-a_0,v=b-b_0\); the coefficients of \(T_{\rm m}\) vanish to total order at least two, since its terms are products of two linear expressions in \(\widetilde G\). The Sylvester resultants give orders at least \(11,11,10,24\) before any division (the two degree-five inputs of the third determinant give ten; the degree-six and degree-twelve inputs of the fourth give \(12+2\cdot6=24\)). The polynomial \(D\) has total order exactly one, by (12)'s formula for \(D(a_0,b)\) and the simplicity of its roots. Thus the local orders of \(R_0,R_1,R_2,R_3\) are at least \(5,5,4,24\).

For small nonzero complex \(u\), exactly five \(b\)-roots of \(R_0(a_0+u,b)\) approach each \(b_0\), and each has \(v=O(u)\). For the latter assertion, all terms of the local expansion have total order at least five, and the coefficient of \(v^5\) at \(u=0\) is nonzero. If \(|v/u|\) were unbounded on roots approaching zero, division of the equation by \(v^5\) would give this nonzero coefficient as its limit. Coefficients of the \(b\)-polynomial vary continuously and its leading coefficient is nonzero at \(a_0\), giving the six root clusters with these multiplicities. The product formula for the \(b\)-resultants now shows \(S_j(a_0+u)=O(u^{120})\): all 30 roots are in these clusters, and each factor from \(R_{j+1}\) is \(O(u^4)\) or better. The seven distinct \(a_0\) therefore give exact characteristic-zero divisibility by \(p_7^{120}\) for all three \(S_j\). This argument does not rely on the order of a modular nuisance factor.

## 5. Leading-unit transfer and conclusion

All underlying rational coefficients are integral at 10007. The checked exact quotients by \(D^6\) remain integral there because \(D\) has lexicographic leading coefficient \(-1\). The replay also compares their coefficients with the corresponding modular constructions. The mask resultant \(R_3\) is not divided in characteristic zero; its modular \(D^{13}\) factor is used solely to split the modular \(b\)-resultant by multiplicativity, with all the degrees checked.

The modular degrees of \(S_0,S_1,S_2\) are \(4500,4170,13260\), and their exact residue gcd is \(p_7^{120}\). The characteristic-zero degree of \(S_0\) is at most \(60\cdot60+30\cdot30=4500\), so that modular degree proves a unit leading coefficient. After the proven monic divisions by \(p_7^{120}\), the first polynomial still has unit leading coefficient and the three modular quotients have gcd one. A common characteristic-zero root would give a common positive-degree factor over \(\mathbb Q\), even if the candidate were originally taken over \(\mathbb R\). Its monic form divides an integral polynomial with unit leading coefficient and hence is integral at 10007; division of each integral quotient by this monic factor preserves integrality. It would reduce to a common factor of the same positive degree, impossible. No singular root with \(p_7(a)=0\) is allowed by the independently exact singular proof.

This excludes the real live-origin quintic, completes the high-label offseed seventeen-site exclusion together with Section 1, and excludes the separately stated lower \(q=1\) seed-only chart at eighteen sites. It does not itself imply an improved unrestricted stage bound and is not an end-to-end Lean theorem.