# Both affine-pivot losses and both half-clock endpoint slices are empty

**Scope.** Take the ordered, all-live, ordinary seventeen-stage ERK11 neighboring chart with two half-clock carriers, both seventh boundaries genuinely new, \(q=10,n=12\), full plateaus \(a,d=1-b\), and actual \(s=c_8=c_9\notin\{0,1,a,d\}\) with outer singleton \(z=c_{10}\ne s,a,d\). Keep the already-earned live measured diagonal and \(K_0\), both actual \(Q\) endpoints and both original fixed-moment determinants. Work in this original physical chronology. **No live raw affine pivot is assumed.**

Both raw affine pivots are now proved live. On the resulting regular chart, the two cases \(a=2\) and \(b=2\), where an active calibrated half-clock reaches the opposite physical endpoint, are also excluded. A last section gives an explicit smaller fixed-width consistency test for the joint two plateau equations, with its zero-cross fallback retained. Generic regular widths and the unconditional ERK11 stage bound are not settled.

## 1. A simultaneous actual rank loss, not two unrelated high-degree projections

The [corrected moment operator](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-FULL-MOMENT-RANK.md) has rank three on the degree-four profiles. Use the original opposing rows \(R_9\) and \(L_7\); in each of the two own bases keep the last two sparse coordinates \(A_f,B_f\) independent while solving. Since the corresponding fixed three-column determinant is live, the two coordinates \(A_f,B_f\) parametrize the entire two-dimensional moment kernel. The raw temporal coefficients \(g_0,g_1\) are its two linear tests, up to the fixed determinant. Actual \(B_f=tA_f\) and the original raw determinant law give \(g_0+t g_1=0\). Thus \(g_1=0\) forces \(g_0=0\), i.e. all four-by-four full-fit cofactors vanish. No reconstruction of the physical \(P\) line or use of \(F_\Pi\) is made in that case.

The monomial moment minor content is live, because the actual moment matrix has rank three and its clearing scales are live. The full temporal row contents are also live. In the raw sparse row its first and fourth entries have, up to fixed live factors, the forms \(x(x-w)E_0\) and \((x-w)(x-w/2)E_0\). The actual \(E_0\) is live by the initial derivative slope, \(w\ne0\), and \(x\ne w\) because the outer active singleton is distinct from its plateau. So the two entries cannot both vanish, even if \(x=0\). This proves the corresponding monomial row is nonzero after the exact basis change and polynomial division used in the [rank-safe temporal law](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-ENDPOINTS-AND-FIXED-RANK.md).

Form both full mixed temporal/moment monomial cofactor vectors before their common contents are divided. With the moment and temporal row contents removed as above, their remaining full-cofactor contents have bidegrees \((39,34)\) and \((33,32)\). The replay verifies that each contains **only** factors of the named live geometric guard polynomials and the factors of the two original fixed determinants. The latter are already live by the [fixed moment atlas](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-INDIVIDUAL-MASK-FINITENESS.md) and the guarded left/right fixed exclusions. The resulting two primitive physical cofactor vectors are proportional by an exact nonzero rational constant (the replay checks all five equalities). This makes rank loss in either orientation imply the same simultaneous width condition:
\[
             q_0(a,b)=q_1(a,b)=q_2(a,b)=q_3(a,b)=q_4(a,b)=0,
\]
where \(q_i\) denote the five **primitive cofactor coefficients**, not an actual nonzero second-pool profile in the putative rank-three kernel. Neither multiplying an actual endpoint by a zero gauge nor dividing by the bad affine coefficients is allowed. In fact both original temporal matrices would have rank three at such a candidate.

## 2. Exact common basepoint elimination

For projection only, use the primitive endpoint cofactor expressions \(q_0\) and \(q_0+\cdots+q_4\), each deflated against the already-live geometric guards. Call them \(Q_0,Q_1\) in this section. Their bidegrees are \((20,18),(22,22)\). The \(b\)-coefficient content of \(Q_0\) in \(\mathbb Q[a]\) is 1, so an entire vertical \(b\)-fibre cannot escape. Their integer \(b\)-resultant has degree 832, captured by a determinant degree bound of 836; its factor degrees and multiplicities are
\[
 1^8,\ 4,\ 8,\ 12,\ 12,\ 20,\ 48,\ 60,\ 328,\
 2^2,\ 4^2,\ 12^2,\ 2^4,\ 8^{36}.
\]
The exact centered CRT uses 71 qualifying primes near \(2^{60}\) and a 4261-bit modulus exceeding twice the 4257-bit integer coefficient bound. One whole 60-bit modular result is also compared with stock FLINT. Every actual affine width projects to this list, even on a specialized leading drop.

The linear factor \(a\) is forbidden. For the following irreducible \(a\)-fields remove the indicated whole monic gcd from \(Q_0\) in the **exact** field, repeating where specified. At the named simple \(a\)-place the remaining polynomial retains its actual \(b\)-degree and leading unit, and its whole residue gcd with \(Q_1\) and **all five** cofactor coefficients is 1. Thus each surviving algebraic \(b\) would reduce to an impossible fibre. Index 0 is the forbidden linear factor; indices here follow the deterministic factor order above.

| Index | Degree,multiplicity | Exact live guard removed from \(Q_0\) | \((p,a)\) | Remaining \(b\)-degree |
|---:|---|---|---|---:|
| 1 | 4,1 | none; leading drop | (23,4) | 17 |
| 2 | 8,1 | \(H\) once | (19,12) | 17 |
| 3 | 12,1 | \(J_0\) once | (37,7) | 17 |
| 4 | 12,1 | \(H-C_2\) once | (17,6) | 17 |
| 8 | 328,1 | none; extra cofactor test | (17,11) | 18 |
| 9 | 2,2 | none; leading drop | (17,7) | 17 |
| 10 | 4,2 | \(b\) once | (37,36) | 17 |
| 11 | 12,2 | \(z_D\) once | (37,3) | 17 |
| 12 | 2,4 | \(b\) once | (19,7) | 17 |
| 13 | 8,36 | \(H\) six times | (17,8) | 12 |

All listed gcd removals are degree one. For indices 5 (degree 20) and 7 (degree 60), the replay reconstructs a candidate exact \(b=r(a)\) using modular rational reconstruction, then **checks** its exact equalities in the characteristic-zero field. For degree 20 it is the root \(U_{\rm w}=C_2-dH=0\); for degree 60 it is \(\beta'=Z_{\rm aux}=0\). \(Z_{\rm aux}\) is used solely as a rational root finder, not an extra condition on actual raw-affine candidates. The live guards removed are \(U_{\rm w}\) and \(\beta'\), respectively. Remove \(b-r\) from \(Q_0\) once, checked by exact synthetic division. The remaining degree-17 polynomials have whole unit gcd with \(Q_1\) and the cofactor coefficients at the simple places \((29,25)\) and \((17,10)\), respectively.

For the remaining degree-48 field, its \(a\)-polynomial divides the exact \(\operatorname{Res}_b(Q_0,r_1)\) of degree 597; \(r_1\) here is the **original right** live derivative pairing numerator. At the full-degree simple place \((p,a,b)=(19,4,9)\), the leading coefficient of \(Q_0\) is a unit and \(Q_0\) has whole gcd \(b-9\) with both \(Q_1\) and \(r_1\). Its \(b\)-derivative is 15 and the \(a\)-polynomial derivative is 3. The exact norm forces an affine guard root of \(Q_0\); both that root and any putative candidate are integral at the place and reduce to the same simple root. Hensel uniqueness makes them equal, so \(r_1=0\) in characteristic zero, impossible. This exhausts all fourteen factors and therefore **both original affine losses**. No ordinary plateau law or projected first-pool compatibility is used for this rank conclusion.

## 3. Both half-clock endpoint slices

The original left half-clock is \(a/2\); the original right is \(1-b/2\). For \(a=2\) or \(b=2\) it is a live active singleton at the opposite endpoint. Do not confuse these cases with a **plateau** at an endpoint or with the middle outer singleton at an endpoint.

Now both fits are live, so impose the actual primitive first-pool projectivity \(F_\Pi\) and the [bilateral actual plateau tests](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-REGULAR-BILATERAL-CORNERS.md), which do not divide by plateau \(P,Q\) or the crossed affine evaluation. \(F_\Pi(2,b)\) is a single irreducible of degree 107, and \(F_\Pi(a,2)\) a single irreducible of degree 111, up to rational scalar. The first has a full-degree simple place \((p,a,b)=(43,2,21)\) with \(b\)-derivative 35 in its monic factor. All actual fit and mark denominators are units there, and \((M_a,M_d)=(29,0)\). The second has \((37,6,2)\) with \(a\)-derivative 7 and marks \((8,20)\). Every candidate therefore fails on its entire exact slice. There is no assumption on clock values being ordered by their stage indices.

## 4. Small fixed-width common-affine test for the remaining regular curve

Use the notation of the bilateral proof: \(X_L,X_R\) are the measured affine remainders scaled at their own endpoints, \(A=X_LX_R\), \(A-PU=\lambda_* D_2\) with \(D_2=(X-s)(X-z)\), and \(\Gamma=(I_1-sI_0)Q(z)/(ab\kappa A(z))\). In the following formula \(W_x\) is the ordinary degree-three integral mark of that proof, already multiplied by \(x-s\). Put \(\Delta_x=Q(x)-fP(x)\) for the actual calibrated plateau response \(f\). The two local pool differences \(\Delta_x\) and \(B_\tau(x)-fQ(x)\) both are live: up to their common nonzero factor, they are \(b_g g(g-f)\) and \(b_g g^2(g-f)\) for the other actual live response \(g\ne f\). The actual bilateral equation now forces \(W_x\ne0\) because \(x\notin\{0,1,s\}\), already earned. These are actual divisors, not generic-width assumptions.

For each of the two sides let \(c\) be its own normalized hull value at its plateau, \(X_{\rm opp}\) the opposite affine remainder and \(F_{\rm opp}\) the opposite cubic calibration in common response units. Define the two measured scalars
\[
 C_x=\frac{\Gamma (x-s)x(x-1) X_{\rm opp}(x)}{f c W_x}
          -\frac{D_2(x)\big(F_{\rm opp}(x)-f\big)}{\Delta_x},
 \qquad x=a,d .
\]
They involve only \(P,Q\), endpoint affine remainders, and the ordinary width integrals. Multiplying the true bilateral mark by the opposite affine value uses
\[
 X_{\rm opp}(x)\,[B_\tau(x)-fQ(x)]
   =c\,[\Delta_x U(x)+\lambda_* D_2(x)(F_{\rm opp}(x)-f)] .
\]
This follows by expanding the two calibrated remainders and using \(A-PU=\lambda_*D_2\). Consequently
\[
 X_{\rm opp}(x) M_x=\lambda_* f c W_x\Delta_x\big[U(x)/\lambda_*-C_x\big].
\]

Let \(C\) be the single affine interpolant of the measured \(C_a,C_d\). The two following fixed-width equalities remove **both** \(U\) and \(\lambda_*\) from the test:
\[
 \begin{split}
 A(z)P(s)C(s)-A(s)P(z)C(z)&=0,\\
 [X^2]A\;P(z)C(z)-A(z)\big(1+P_1[X^1]C\big)&=0 .
 \end{split}
\]
Indeed if \(C=U/\lambda_*\) they follow at \(s,z\) and by comparing the quadratic coefficient. Conversely their simultaneous vanishing implies \(C(z)\ne0\): otherwise the first equation gives \(C(s)=0\), and the second gives \(A(z)=0\). Set \(L=A(z)/(P(z)C(z))\). Then \(A-L(PC+D_2)\) has two distinct roots \(s,z\) and leading quadratic coefficient zero, so it is identically zero. By the unique measured affine interpolation and leading coefficient this gives \(L=\lambda_*, C=U/\lambda_*\). Thus the two tests are equivalent to the two **crossed** ordinary marks. For full equivalence to the true marks, retain the triangular endpoint-normalized bilateral fallback at each side with \(X_{\rm opp}(x)=0\). The fixed-width criterion uses no third-pool reconstruction, unknown product or leading-profile denominator on its regular legs, and explicitly keeps the zero-cross fallback.

This is an inexpensive fiber test, not a small certified global resultant over all \(a,b\). In particular the coarse single-prime exploratory two-norm calculation is not used to discard any other width or to claim a generic chart closure.

The standalone replay uses python-flint 0.9.0 and the adjacent native interpolation helper. Invoke `python3 -B replay_erk11_neighbor_affine_and_half_endpoints.py`; no checkpoint or giant regular-width norm is needed (12.200 seconds on the verified default run). The affine and half-endpoint assertions use exact arithmetic after the inherited ordered geometry. The tableau rank transfer and coefficient-field arguments remain mathematical, not a new full Lean theorem.
