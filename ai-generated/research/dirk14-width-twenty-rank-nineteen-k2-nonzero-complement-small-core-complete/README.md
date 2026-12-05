# Nonzero complements with a small forward core are impossible

**Theorem (real, scoped).** In the original real ordinary lower triangular 20-stage Runge–Kutta order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\), assume zero ordinary weighted moving coupling, \(\dim U_r=2\), \(U_r\not\subset M_4\), and \(\dim M_4=3\). A nonzero complementary local reflected clock after projection of the true \(M_2\) is impossible when \(\dim U_f\le1\). This theorem, the [two-dimensional forward core exclusion](../dirk14-width-twenty-rank-nineteen-k2-nonzero-complement-forward-core-two/README.md), and the two zero-complement closures ([last double](../dirk14-width-twenty-rank-nineteen-k2-zero-last-double-complete/README.md), [middle double](../dirk14-width-twenty-rank-nineteen-k2-middle-double-zero-complete/README.md)) discharge the stated zero-coupling rank-three fourth cell with \(U_r\not\subset M_4\). The two double placements exhaust the possibilities here by the four strict gains from \(\dim M_2=1\) to \(\dim M_6=6\) and \(\dim M_4=3\). Nonzero moving coupling and other fourth ranks are not addressed here.

We will recover a polynomial factor for the actual forward head in each possible invariant-core arrangement. A common degree-six scalar primitive then excludes all of these arrangements.

## 1. The three forward arrangements are exact low-grade spaces

Use original forward indexing, \(C=\operatorname{diag}(\mathbf c)\), \(B=\operatorname{diag}(\mathbf b)\), genuine numerical and pure spaces \(E_j,F_j\), with grade equal to rooted tree size minus one. Write \(\beta\) for the original terminal clock and \(s_0=1-\rho\) for the original complementary clock. The true \(M_2=\mathbb R\mathbf q\) is clock-local at \(\beta\), and the local reverse core \(U_r\) has its two directions at \(\beta,s_0\), possibly the same clock. From the [rank-three dispatcher](../dirk14-width-twenty-rank-nineteen-k2-rank-three-clock-dispatch/README.md), \(s_0\) is non-Gauss, and the actual retained weight block there is nonzero. In particular the latter is not merely a numerical quadrature pool.

Use the [forward fibre theorem](../dirk14-width-twenty-rank-nineteen-k2-zero-last-double-complete/README.md), in its part common to both fourth-rank-three placements. Let \(z=\dim U_f\le1\), and let \(\mu:F_6\to\mathbb R\) be the true weighted map to the complementary quotient after projecting \(\mathbf q\). It vanishes on every local invariant direction at a clock different from \(s_0\), and \(\mu(\mathbf w P(C))=P(s_0)\mu(\mathbf w)\) on the forward head band. It is nonzero on \(U_f+\mathbb R\mathbf w\) by calibration against the actual \(L_7(\mathbf c)\) at the non-Gauss fibre. Here
\[
 F_6=U_f+\mathbf w\mathcal P_{5-z}(C),\qquad
 F_7=U_f+\mathbf w\mathcal P_{6-z}(C).
\]
The genuine \(E_6\) and \(E_3\) have identical traces on every clock fibre, and
\[
       F_j=(U_f+\mathbf w\mathcal P_{j-1-z}(C))\cap\ker\mu,\qquad j=3,4 .
\]
The same equality holds for \(j=2\): the true clock advances give the numerator cap \(1-z\) from \(F_2\) by comparing any first excessive degree in \(F_6\), and \(BF_2\subset M_2\) implies the kernel condition. The cap has dimension two, \(\mu\) is nonzero on it, and \(F_2\) is the actual line spanned by the nonzero quadratic defect
\[
                      \mathbf g\coloneqq A\mathbf c-\mathbf c^{\odot2}/2 .
\]
Write \(g\)- and other head polynomials entrywise.

There are now three possibilities.

* **Case A: \(z=1,\ \mu|_{U_f}\ne0\).** The invariant line \(U_f\) is supported at \(s_0\). Adjusting the head by its unique invariant \(\mu\)-component gives a genuine moving generator of \(F_2\), so the forward bands can use \(\mathbf g\) as head. The three low spaces are exactly \(\mathbf g\mathcal P_0,\mathbf g\mathcal P_1,\mathbf g\mathcal P_2\). In particular \(\mathbf g^{\odot2}=\mathbf g\odot R(\mathbf c)\) for \(\deg R\le2\), by the actual grade-four product. For \(L_7(\mathbf c)\) the genuine band gives \(\mathbf u+\mathbf g\odot S(\mathbf c)\) with \(\mathbf u\in U_f\), \(\deg S\le5\).

* **Case B: \(z=0\).** The three low spaces use the head \((C-s_0 I)\mathbf w\) times polynomial degrees zero, one and two. We may choose \(\mathbf w\) scaled so that \(\mathbf g=(C-s_0 I)\mathbf w\). Again \(\mathbf g^{\odot2}=\mathbf g\odot R(\mathbf c)\), \(\deg R\le2\), and now \(L_7(\mathbf c)=\mathbf w\odot S(\mathbf c)\), \(\deg S\le6\).

* **Case C: \(z=1,\ \mu|_{U_f}=0\).** Here \(F_2=U_f=\mathbb R\mathbf g\) is a one-clock invariant line, supported at a numerical clock \(\gamma\). The true \(F_3=\mathbb R\mathbf g+\mathbb R\mathbf f\) uses \(\mathbf f=(C-s_0 I)\mathbf w\). The actual products \(\mathbf g^{\odot2}\in F_4\) and \(\mathbf g\odot\mathbf f\in F_5\) are clock-local, hence belong to \(U_f=\mathbb R\mathbf g\). Consequently both vectors \(\mathbf g,\mathbf f\) have constant entries on the nonzero support of \(\mathbf g\); its rows agree on \(E_3\), hence on \(E_6\). Since \(\mathbf f^{\odot2}\in F_6\), write it as \(\mathbf u+\mathbf w\odot R_4(\mathbf c)\) with \(\deg R_4\le4\). The vector \(\mathbf f^{\odot2}\) vanishes on every original row at \(s_0\), so \(\mu(\mathbf f^{\odot2})=0\), because the weighted map and reverse projection preserve each clock fibre, including if the projected \(\mathbf q\) pivot lies there. Since \(\mu(\mathbf u)=0\) and \(\mu(\mathbf w)\ne0\), this earns \(R_4(s_0)=0\). Thus \(R_4=(x-s_0)R\), \(\deg R\le3\), and
\[
 \mathbf f^{\odot2}=\mathbf u+\mathbf f\odot R(\mathbf c),\qquad
 L_7(\mathbf c)=\widetilde{\mathbf u}+\mathbf w\odot S(\mathbf c),\qquad
 \deg S\le5 .
\]
Both invariant terms are supported on \(\operatorname{supp}\mathbf g\).

These are actual grade-three and grade-four identities, not assumptions about a proposed pure model.

## 2. The physical row census forces the polynomial factorizations

In cases A and B call a row exterior if its clock differs from \(s_0\). In case C also omit \(\operatorname{supp}\mathbf g\). The head on the exterior rows is \(\mathbf h=\mathbf g\) in cases A,B and \(\mathbf h=\mathbf f\) in case C. In all cases an exterior row with \(h_i=0\) has a Gauss clock, and one with \(h_i\ne0\) satisfies \(h_i=R(c_i)\) by §1. The entire numerical \(E_6\) profile at a fixed exterior clock depends only on this head value: in A the full forward band is generated by \(\mathbf g\) off \(U_f\); in B,C the original \(\mathbf w\) is recovered from the exterior head by division by the nonzero number \(c_i-s_0\).

Every clock-local relation in \(M_7\) lies in \(U_r\), by the true degree-four moving band on at least six labels. Thus each physical duplicate within either the zero-head or the nonzero-head type at a given exterior clock gives an independent local \(M_7\) relation. The two types are counted separately even when they have the same clock. All such duplicate excesses across the exterior have total at most one (the \(\mathbf q\) line, if \(\beta\ne s_0\)), and zero if \(\beta=s_0\) or all \(\operatorname{supp}\mathbf q\) has been omitted. The at most seven Gauss zero-head labels therefore cost at most seven additional representatives.

For completeness the number of omitted rows in each arrangement is bounded using the actual equality of \(E_3\) and \(E_6\) traces. The row count on a fibre cannot exceed its trace dimension plus the local reverse dimension.

* In A the \(s_0\) trace has dimension at most two (scalar constant plus its \(\mathbf g\) value). Thus if \(\beta=s_0\) there are at most four omitted rows and no exterior duplicate excess; otherwise there are at most three omitted rows and at most one duplicate excess. At least nine distinct exterior live labels remain.
* In B the \(s_0\) trace is scalar only since \(\mathbf g=0\) there. Thus at most three rows are omitted if \(\beta=s_0\), and at most two otherwise. Accounting for the duplicate excess as above leaves at least ten distinct exterior live labels.
* In C the \(s_0\) trace has dimension at most \(1+\mathbf1_{\gamma=s_0}\), since \(\mathbf f=0\) there. If \(\beta=s_0,\gamma=s_0\) there are at most four omitted rows. If \(\beta=s_0,\gamma\ne s_0\) there are at most three rows on \(s_0\), and the constant-profile \(\mathbf g\) support has just one row (no local reverse relation outside \(s_0\)); again at most four are omitted, with no exterior duplicate excess. If \(\beta\ne s_0,\gamma=s_0\) at most three rows are omitted. Otherwise the \(s_0\) fibre has at most two rows and \(\operatorname{supp}\mathbf g\) at most two, by agreement on its one-clock \(E_6\) profiles and the single local dimension available away from \(s_0\). If four rows are omitted in this last case, the two \(\mathbf g\)-rows have a difference covector that must span \(\mathbf q\); thus its whole support was omitted. In all subcases there are at least nine distinct exterior head-live labels.

In A the equation \(L_7(c_i)=R(c_i)S(c_i)\) holds at the head-live exterior labels. Its polynomial difference has degree at most seven, and more than seven distinct zeros. Hence \(L_7=RS\); \(R\) is a quadratic factor of \(L_7\).

In B,C instead \((c_i-s_0)L_7(c_i)=R(c_i)S(c_i)\) at those exterior head-live labels. This difference has degree at most eight; the census gives at least nine distinct zeros. Hence
\[
                                  (x-s_0)L_7(x)=R(x)S(x).
\]
The degree of \(R\) is exactly two in B and exactly three in C, since the respective degrees of \(S\) are at most six and five. The factor \(x-s_0\) is distinct from all seven Gauss factors, because \(s_0\) is non-Gauss. Thus in all cases the monic factor corresponding to \(R\) consists of two or three distinct roots from the Gauss set, allowing at most one additional root \(s_0\) in B or C, not a repeated factor.

## 3. A common primitive equation at the actual first weighted Gauss row

Use the first original physical raw weighted proper Gauss row outside terminal clock \(\beta\), with label \(d\). It exists from the exact seven Gauss pools, and \(U_r\) vanishes there. The [original forward coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#2-weighted-multiplication-is-either-pure-core-or-injective-on-the-head) gives \(BF_7\subset U_r\) (the true \(F_7=F_6+CF_6\)), so all pure \(F_7\) values at that actual weighted row are zero. Scalar primitive outputs for degree at most six are therefore exact, and \(A(\mathbf h\odot P(\mathbf c))\) is zero there when \(\deg P\le3\); the genuine \(\mathbf h\) belongs to \(F_2\) or \(F_3\).

Let \(P(x)=(x-s_0)(x-d)\), with an additional factor \(x-\beta\) if \(\beta\) is a Gauss root. In the actual prefix through \(d\), the input \((R(\mathbf c)-\mathbf h)\odot P(\mathbf c)\) contributes zero. At all \(s_0\)-rows this follows from the factor \(x-s_0\). The separate pure \(\mathbf g\) mask in C has constant \(\mathbf h\) there and fixed clock, so the input on its support is a multiple of \(\mathbf g\); its total output vanishes since \(A\mathbf g\in F_3\). On any exterior live row the head equals \(R\). Finally a zero-head exterior row must be at a Gauss clock. At a Gauss clock other than \(\beta\), a raw weighted row exists and is necessarily zero on the pure directions of \(F_6\), in particular on \(\mathbf h\) and on the separate mask in C. It is exterior, and no other exterior zero-head row at that clock can exist: they would agree on \(E_6\) and give a local relation outside \(U_r\). The firstness of the selected weighted row thus leaves only its own label \(d\) among those preceding or current zero-head rows, killed by \(x-d\). Any zero-head row at \(\beta\) is killed by its extra factor. This argument uses the actual physical ordering and allows all signed weights.

Consequently the exact scalar and marked outputs require
\[
                              \int_0^d R(x)P(x)\,dx=0 .                        \tag{1}
\]
Normalize \(R\) to monic, which preserves this vanishing condition. Its roots are now from the finite algebraic factor choices in §2. The case of a cubic factor containing only Gauss roots is already excluded by the exact integral replay of the [two-dimensional forward core result](../dirk14-width-twenty-rank-nineteen-k2-nonzero-complement-forward-core-two/README.md#exact-roles-and-replay). The remaining choices are a quadratic from Gauss roots, a quadratic with \(s_0\) and one Gauss root, and a cubic with \(s_0\) and two Gauss roots.

## Exact roles and replay

The actual first-three dispatcher gives 21 linear roles for \(\rho\) as \(2ab(a+b)/(6ab-a^2-b^2)\) with an unordered Gauss pair, and 42 whole quadratic roles
\[
                 (2g+h)\rho^2+(2g^2-6gh)\rho+g^2h=0
\]
with an ordered distinct Gauss pair. For the new cubic-with-\(s_0\) and two quadratic possibilities there are \(21+21+7=49\) factor choices. For each of the 63 complement roles there are seven target Gauss roots \(d\), then either no extra terminal factor or one of the other six Gauss roots as \(\beta\). All overlaps among these and the selected Gauss factors are allowed. This gives 21,609 roles without the terminal factor and 129,654 with it.

In each test \(s_0=1-\rho\); the integrated polynomial is affine or quadratic in \(\rho\), since \(x-s_0\) occurs once in \(P\) and possibly once in the factor \(R\). The leading coefficients of the complement equations, the Gauss polynomial leading coefficient, and the primitive denominators \(1,\dots,7\) are units at both split primes \(1000291,1000381\). The replay evaluates the affine or quadratic polynomial directly in the linear roles, and reduces it in the **entire** monic quadratic quotient in the quadratic roles, checking its class is a unit. The original Gauss roots are integral and reduce bijectively to the seven simple residue roots at a place over either prime. The candidate complement is integral after its unit normalization. Thus the computed units exclude exact vanishing in the original number field, including a quadratic whose root does not belong to the base residue field. No division by a potential residue coincidence of \(s_0,\beta,d\) or the chosen roots is made.

Both independent modes pass every new role; the pinned two-dimensional core packet supplies the 108,045 already excluded cubic-without-\(s_0\) roles. This is a mathematical exclusion over the reals with exact finite replay, not a whole-tableau Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
