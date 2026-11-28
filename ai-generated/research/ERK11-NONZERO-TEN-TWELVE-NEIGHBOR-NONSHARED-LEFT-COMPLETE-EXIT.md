# Complete original-left nonshared fixed-moment exit in the neighboring ERK11 chart

**Scope.** This is the ordered all-live, ordinary 17-stage ERK11 topology with two half-clock carriers, both seventh boundaries genuinely new, \(q=10,n=12\), both full plateau pairs, and the lone dormant row actually at physical 9 with \(s=c_8=c_9\notin\{0,1,a,d\}\). Here \(b=1-d\), the other singleton \(z=c_{10}\) is distinct from \(s,a,d\), and the measured diagonal and \(K_0\ne0\) are live. In this **original** chronology the nonshared original-left fixed-moment factor \(F_L\) of bidegree \((36,34)\) is impossible. No reflection of the order conditions is assumed.

The [actual endpoint exits](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-ENDPOINTS-AND-FIXED-RANK.md), the two single-endpoint packets, the [original-left temporal exit](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-NONSHARED-LEFT-TEMPORAL-EXIT.md), and the [left quartic-leading exit](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-NONSHARED-LEFT-QUARTIC.md) already cover the endpoint, rank, and degree losses. The present argument exhausts the remaining endpoint-live, rank-four, quartic shape case. Combined with the shared-left and previously finished right exits, this forces **both original fixed-moment determinants to be live** in the remaining guarded neighboring topology. Fully pivotable widths, other fixed chronologies, and any unrestricted numerical stage bound are outside this conclusion. After the inherited ordered geometric facts, the projection and fibre arguments are characteristic zero.

## 1. Exact equations without exchanging the physical sides

Let \(Q\) denote the actual second response-pool profile, on a common physical coordinate \(X\). The left full compensated-temporal matrix has actual rank four. Its primitive monomial cofactor vector therefore measures the same \(Q\) up to a nonzero scalar. The left and right primitive coefficient vectors differ by a nonzero rational constant: their mutual cross minors vanish, and each vector has polynomial gcd one, so in a fraction-field proportionality a coprime numerator and denominator must both be rational units. The replay checks this exact proportionality. Only the **left** actual rank-four hypothesis is needed to read \(Q\), and the duplicate is still at the original \(8,9\) positions.

The true first-pool affine shapes in each own coordinate can be formed from this common \(Q\) by the [sparse normalization](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-K-LIVE-REGULAR-FINITE.md). For example for plateaus \(0,w\), derivative pairings \(\ell_0,\ell_1\), and coefficients \(q_i\) of the own \(Q\), the cleared sparse coordinates use
\[
 B=-2w\ell_1 Q(0),\quad T=2(\ell_0 Q(w)+\ell_1Q(0)),\quad
 W=w^3 \ell_0\ell_1 q_4,\quad V=8\ell_0\ell_1 Q(w/2),
\]
\[
 A=w^3\ell_0\ell_1(q_3+3wq_4/2)+V+(\ell_0-\ell_1)T,
 \quad P_1=TA-WB,\quad P_0=VB-wP_1/2 .
\]
Any content removed from the two sparse numerators is live at an actual fit (the \(B\) read is nonzero). The content removed from the two \(P\) coefficients is likewise live because the actual first-pool affine profile is nonzero. Use this formula first in \(X\) for the left and then in its own \(Y=1-X\) for the original physical right, with its own derivative pairings. The true common first-pool line forces
\[
    P_{L,0}P_{R,1}+P_{L,1}(P_{R,0}+P_{R,1})=0 .
\]
After dividing only by named live geometric factors, this is the primitive \(F_\Pi\) of bidegree \((111,107)\). It is the same polynomial as in the original-right mask, but here it is measured from the actual **left** rank-four shape. There is no right unordered product or right fixed-fit inversion in this necessity argument.

The independent terminal condition is the [right-hull-free ordinary right plateau law](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-LEFT-SHAPE-RIGHT-PLATEAU.md). Specifically, with its measured \(f,B_{1,R}(b),\Xi_R,H_L,\widehat H,W_d,G_R,\widehat\lambda\), it is
\[
 f B_{1,R}(b)\,[\Xi_R(d)(f_L(d)-f)+H_L(d)\widehat H(d)] W_d
   =G_R\widehat\lambda\,d(d-1)[Q(d)-fP(d)].
\]
The right scaled remainder \(\Xi_R\) is read from the two original derivative pairings, and \(G_R=\gamma/t_R\) from the actual singleton **row 10** at \(z\). This remains a physically independent test even though both compensated shape equations are paid.

## 2. Exact projection and completeness of affine fibres

Form \(N(a)=\operatorname{Res}_b(F_L,F_\Pi)\) using primitive integer bivariates. Its degree is \(7516\), with the 22 factors in the following tables, including multiplicity. Every actual affine solution projects to this list, even if one original leading coefficient vanishes. \(F_L\) is irreducible of positive \(b\)-degree, as found by the exact factorization of its fixed mask, so the coefficients of \(F_L\) cannot all vanish in an algebraic \(a\)-field. Otherwise the minimal polynomial of \(a\) would divide the full bivariate \(F_L\). In particular all unresolved affine widths can be embedded into algebraic extensions of simple \(a\)-places, after taking \(a\) in its exact factor field.

The unprojected degree bound is \(36\cdot107+34\cdot111=7626\). If \(A,B\) are the primitive bivariates and \(m,n\) their \(b\)-degrees, the Sylvester coefficient bound is \(\|A\|_1^n\|B\|_1^m\). Indeed on the complex unit circle in \(a\), the norm of each Sylvester row is at most the corresponding \(\ell_1\) coefficient sum; Hadamard bounds the determinant and the unit-circle coefficient formula bounds each integer coefficient. The bound has 39706 bits. 662 qualifying primes near \(2^{60}\) give a 39721-bit CRT modulus exceeding twice the coefficient bound. For each prime the native replay interpolates the exact modular Sylvester determinant at 7627 \(a\)-values preserving both \(b\)-degrees. There are at most the sum of the two leading polynomial degrees in excluded \(a\)-values; all interpolation sets are therefore sufficient. One whole 60-bit polynomial also matches the stock multivariate FLINT resultant coefficient for coefficient. Centered CRT gives the exact integer determinant, not just an observed stable reconstruction.

The linear projection factor is \(a^{198}\), which violates the live left width. Here are all factors that can be handled by ordinary exact saturation and degree-aware whole-fibre tests. The row index is the deterministic factor order of the replay, starting at \(0\) for \(a^{198}\). At the listed simple places the remaining \(F_L\) has exactly its true local \(b\)-degree, with unit leading coefficient, and its **whole** residue gcd with \(F_\Pi\) is \(1\). Guard removals are made first over the exact field \(\mathbb Q[a]/J\) of the irreducible factor \(J\). Each listed repetition removes a degree-one gcd; both residual leading losses and residue degrees of \(F_\Pi\) are explicitly computed.

| Index | Degree, multiplicity | Exact live guard removed from \(F_L\) | \((p,a)\) | Remaining \(b\)-degree |
|---:|---|---|---|---:|
| 1 | 2,1 | \(C_2\) once | (23,21) | 33 |
| 2 | 4,1 | \(C_2\) once | (19,15) | 33 |
| 4 | 12,1 | \(C_2\) once | (23,3) | 33 |
| 8 | 8,3 | none | (19,8) | 33 |
| 10 | 4,4 | none | (23,4) | 33 |
| 11 | 4,8 | \(b\) once | (19,16) | 33 |
| 12 | 8,8 | \(b\) once | (17,14) | 33 |
| 13 | 8,12 | \(H\) twice | (37,12) | 32 |
| 14 | 12,12 | \(H-C_2\) twice | (37,15) | 32 |
| 17 | 12,14 | \(K_0\) twice | (37,3) | 32 |
| 18 | 12,15 | \(J_0\) twice | (37,7) | 32 |
| 19 | 2,30 | none | (17,7) | 31 |
| 20 | 2,64 | \(b\) three times | (19,5) | 31 |
| 21 | 8,352 | \(H\) eleven times | (19,13) | 23 |

\(C_2\) and \(H-C_2\) are measured numerators of \(s\) and \(1-s\), and \(H\ne0\). For three other factors the replay identifies exact named guard roots before the same whole-fibre test:

| Index | Degree, multiplicity | Exact removal in the \(a\)-field | \((p,a)\) | Remaining \(b\)-degree |
|---:|---|---|---|---:|
| 3 | 9,1 | \(b-1\) once, because the original right derivative \(\left.r_1\right\vert_{b=1}\) vanishes in this field | (17,9) | 33 |
| 15 | 20,12 | \(b-r\) twice at the exact \(U=0,\ C_2-dH=0\) root | (29,25) | 32 |
| 16 | 60,12 | \(b-r\) twice at the exact \(\beta'=0,\ Z_{\rm aux}=0\) root | (59,38) | 32 |

The first row does **not** assume \(b=1\) forbidden everywhere; it verifies the exact failure of the named live derivative in the field. In the other rows modular reconstruction only searches for a candidate \(r\), and exact evaluations plus synthetic division verify the root and multiplicity in the characteristic-zero field. \(Z_{\rm aux}\) is the small left temporal-loss determinant used only to locate the forbidden guard root, **not** an asserted equation on the live rank-four chart.

For three further factors use an exact guard-resultant plus a whole simple-fibre comparison. \(Q_0=Q(0)\) is a true live endpoint. \(Q_s=Q(s)\) is also live: the unique active row at the repeated clock is actual row 8, and the dormant row has no \(F\)-response. Thus the second pooled mass at this clock is \(b_8F_8^2\ne0\), and the Vandermonde denominator and scale measuring \(Q(s)\) are nonzero. In these two guards the primitive normalization removes only already-live geometric factors.

| Index | Degree, multiplicity | Exact auxiliary norm used; degree | \((p,a,b)\) | \(a\)-derivative, \(b\)-derivative |
|---:|---|---|---|---|
| 5 | 44,1 | \(\operatorname{Res}_b(F_L,Q_0)\), 1311 | (29,7,3) | 18,4 |
| 6 | 150,1 | \(\operatorname{Res}_b(F_L,Q_s)\), 630 | (23,14,6) | 17,19 |
| 9 | 54,3 | \(\operatorname{Res}_b(F_L,K_0)\), 210 | (29,23,6) | 4,17 |

Each named irreducible \(J(a)\) divides its corresponding characteristic-zero auxiliary norm exactly. For all three the exact \(F_L\) leading coefficient in \(b\) is a unit at the displayed place, and \(F_L\) has **whole** residue gcd \(b-b_0\) with both \(F_\Pi\) and the guard. The leading unit means the exact zero norm gives an affine guard root of \(F_L\), and any such root and any candidate \(b\) are integral at this place. They reduce to the same simple \(F_L\) root, hence are equal by uniqueness of the simple Hensel lift. This forces the guard to vanish in characteristic zero; no residue guard zero is used by itself. The same leading-unit integrality proves the empty-fibre implication in the earlier two tables, even when the specialized polynomial degrees are below their generic degrees.

## 3. The whole degree-2247 factor

The sole remaining factor \(J\) of degree \(2247\) and multiplicity one has its full-degree simple place \(a=29\bmod41\) with derivative \(31\). At the place, \(F_L\) retains full \(b\)-degree \(34\) and its whole residue gcd with \(F_\Pi\) is \(b-33\). The derivative in \(b\) of \(F_L\) there is \(19\). Consequently every candidate in this entire coefficient field, not just a sampled tableau, must reduce to \(b=33\) under this embedding. All rational guards in the mark are units, with the literal left and right full fit cofactors separately measured. Their actual physical \(P\) lines agree projectively at the place.

For the measured original-left shape the residues are
\[
 Q=(32,1,27,16,13),\quad P=(16,19),\quad
 \Lambda_L=(26,8),\quad\Xi_R=(9,15),\quad\widehat H=(24,17).
\]
Here \(G_R=5,\ \widehat\lambda=2,\ W_d=7,\ \kappa=21,\ t_L=19\). The two sides of the **actual ordinary right-pair law** are \(21\) and \(5\), so their difference is \(16\bmod41\). A characteristic-zero actual solution would obey the law and reduce through its unit denominators. This excludes this whole last fibre, completing the original-left mask.

## 4. Replay and proof boundary

With python-flint 0.9.0 on Linux, keep `native_resultant.py` beside `replay_erk11_neighbor_nonshared_left_complete.py` and invoke `python3 -B replay_erk11_neighbor_nonshared_left_complete.py`. No stored coefficients are needed for the default command; `--workers 1` limits simultaneous modular jobs. The main exact CRT and factorization first completed in 483.624 seconds using three workers, recorded separately in `exact-neighbor-nonshared-left-projection.log`. The finite-fibre log uses that completed projection's SHA-checked scratch factor checkpoint, checks a whole 60-bit factor product against the stock resultant, and reruns every finite fibre and bounded auxiliary norm (41.185 seconds). The optional `--precomputed-factors` route only audits the latter layer and is not a substitute for rebuilding the main exact CRT. The geometric/order-condition transfer and local-field argument are mathematical and the finite calculation is exact, not an end-to-end Lean formalization.
