# Proposed bounded p7 residue selector for an actual late retained origin

**Status.** Written selector design only, never run. It addresses exactly the late extra retained origin chart in the [p7 good-place theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-good-place/README.md), with an actual origin strictly after the fourth proper retained clock and before the first physical pole. Other fifth/sixth pole placements, other exterior allocations and the unrestricted 20–21 bound are outside the design.

Every operation would concern algebraic residues in characteristic seven, not a scan of Gauss roles or of elements of large finite fields. A surviving residue is retained. A timeout, bad input pin, failed exact arithmetic verification or uncovered pivot is a diagnostic, not an exclusion.

## 1. An exact nonzero degree-at-most-32 ground polynomial

Double all physical clocks in the residue formulas, so the nominal Gauss pole is \(1\) and the scaled monic complementary quartic is \((x-1)^4\). Let \(s=2(r+e)\), \(k=1/s\), \(u=re/(r+e)^2\), \(D=6u-1\), and \(\tau=u/D\). The previous good-place theorem guarantees that \(u,D,k,9u-2,4u-1,24u-5\) are all units. It pays both \(W_3(0)\ne0\) and \(W_3(1)\ne0\) in this residue normalization, and the first three residue roots are nonzero and pairwise distinct. No assertion is made that the fourth residue is distinct from them.

The normalized variable \(z=x/s\) yields quartic profile \((z-k)^4\) and primitive \(z^4/4-z^3/3+uz^2/2\). Write \(r_i=D^2 R_i\) for the quartic remainder coefficients and \(c_i=12D^2 C_i\) for the primitive remainder coefficients modulo the normalized cubic. The literal formulas are
\[
\begin{aligned}
 r_2&=D^2(1-u-4k+6k^2)+uD(1-4k)+u^2,\\
 r_1&=D^2(-u+4ku-4k^3)+uD(-1+4k)-u^2,\\
 r_0&=u^2 D(1-4k)+u^3+k^4 D^2,\\
 c_2&=(4u-1)(27u^2-12u+1),\quad
 c_1=9u^2(4u-1),\quad c_0=u^2(1-3u).
\end{aligned}
\]
By \(c_i=12\lambda r_i\), for units \(u,4u-1\) two necessary equations are exactly
\[
 F=9u^2 r_2-(27u^2-12u+1)r_1=0,\qquad
 G=9(4u-1)r_0-(1-3u)r_1=0 .
\tag{1}
\]
The \((\deg_u,\deg_k)\) bounds are \((5,3),(4,4)\); \(G\) has degree four in \(k\) whenever \(D,4u-1\) are units. Let \(\mathcal P(u)\) be the padded \(3,4\) Sylvester determinant in \(k\) over \(\mathbb F_7[u]\), with both polynomials written in decreasing powers of \(k\). Four rows come from \(F\) and three from \(G\), so \(\deg_u\mathcal P\le4\cdot5+3\cdot4=32\). Any common finite root implies vanishing of this determinant, also if \(F\) loses degree. Do not cancel a \(k\)-leading factor of \(F\).

This is a nonzero determinant: at \(u=3\) the two full-degree specializations are \(F=5k^3+6k^2+1\), \(G=2k^4+6k^3+k+2\). The remainder of \(G\) modulo \(F\) is \((k+1)^2\), and \(F(-1)=2\), so the determinant is nonzero there. As a separate arithmetic sanity check there is no admissible ground-field \(u\): the guards leave only \(u=3,5\). At 5 one has \(F=6k^2+4k+5\), with roots 5 and 6, and \(G=3(k^4+5k+3)\), nonzero at both. This ground observation does not discard any extension-field fiber.

## 2. Common residue quantities without adjoining first-three roots

At any retained \((u,k)\) fiber put \(s=1/k,\ P=us^2,\ t=s\tau\). In the following formulas \(r,e\) denote the two roots of \(x^2-sx+P\), but no roots need to be adjoined:
\[
 W=(x^2-sx+P)(x-t),\quad W_0=W(0),\quad
 p_0=x(x^2-sx+P),\quad p_1=xW,\quad
 \lambda=c_1/(12r_1).
\]
The denominator \(r_1\) is a unit for any actual fiber, because \(c_1\ne0\) and \(\lambda\) is a unit. Check both equalities \(c_i=12\lambda r_i\) for \(i=0,2\); no branch may ignore a proportionality equation. Use the scaled exact definitions
\[
 \alpha=\frac{s u}{5(9u-2)},\quad
 \alpha_0=\alpha-t,\quad \kappa=-\frac{6(1-4u)}{5(9u-2)},\quad
 \theta=1/5-\kappa/4,\quad \mu_0=\lambda\alpha_0,
\]
\[
 U(x)=(1/4-\lambda)x-\lambda/W_0,\quad
 V(x)=\theta x^2+(\alpha_0+\kappa x)U(x),\quad
 L(x)=x(1+\theta)+\kappa U(x)-\alpha .
\]
These are the actual quantities after rescaling the monic quartic and clocks, not interpolants from a hypothetical lower triangular pooled operator. If a clock is scaled by 2, a scalar primitive of a monic degree-\(j\) input scales by \(2^{j+1}\), \(U,\alpha,\alpha_0,\mu_0,L\) scale by 2, \(V\) by \(2^2\), \(\lambda,\kappa,\theta\) are unchanged, and \(W\) scales by \(2^3\). Consequently the forthcoming equations are homogeneous under this change. At a unit fourth clock \(X=\bar d\) the common polynomial read is
\[
        F_4(X)=X(X-t)U(X)-(X+U(X))V(X)=0 .
\tag{2}
\]
It has degree at most three and nonzero constant \(-\alpha_0 U(0)^2\). Do not require its leading coefficient nonzero or divide by \(V(X)\) in the noncollision branch.

For a variable fourth label \(X\), let \(A_X(x)=J[(x-X)p_1](x)\), of degree six in \(x\) and with coefficients affine in \(X\). Integrate using \(1,2,\ldots,6\) only. Work in the monic quotient by \(W(x)\); since \(W(1)\ne0\), \(x-1\) is invertible. For instance its inverse there is \(-[W(x)-W(1)]/[(x-1)W(1)]\). Define two degree-at-most-two remainders
\[
 I_X(x)=\operatorname{rem}_{W(x)}
                   \left[-\frac{A_X(x)/x}{(x-1)^3}\right],\qquad
 N_2(x)=\operatorname{rem}_{W(x)}
                   \left[-\frac{x^6}{(x-1)^3}\right].
\tag{3}
\]
The \(A_X(x)/x\) is an exact polynomial quotient from its zero constant; no scalar value at \(x=0\) is being divided. Verify (3) by multiplying back modulo the monic \(W\). These remainders are the [actual grade-five and multiplied grade-six fits](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-collision-hermite/README.md) on \(r,e,t\) after division of each fitted polynomial by the formal factor \(x\) earned at the extra origin. In particular \(R_3=x I_X\) in residue. The source shows the exact dependence of the grade-five membership on the earlier full commutator; no separate irredundancy is claimed.

## 3. Noncollision: \(X-1\) unit, but \(W(X)\) may vanish in residue

The exact [late-origin commutator](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-fifth-late-origin-read/README.md) uses the actual \(Z=(d-\rho)/P_4(d)\). In this branch its reduction is \(1/(X-1)^3\), with the stated unit guard. Multiplying through before any division by a diagonal produces
\[
            N(X)=\mu_0 X L(X)(X-1)^3-W_0 V(X)^2=0 .
\tag{4}
\]
The separate computational grade-five read from the pinned Hermite source has
\[
            B(X)=X(X-1)^3 I_X(X)+A_X(X)=0.
\tag{5}
\]
These polynomials have degrees at most five and seven in \(X\). The latter allows a formal quotient calculation rather than adjunction of either initial quadratic root.

One may also test the **cross-multiplied** grade-six pole condition
\[
\begin{split}
 H(X)={}&(X-1)^3 W(X)\big[A_X(1)N_2(1)-I_X(1)\big]\\
        &+ A_X(1)W(1)\big[-X^6-(X-1)^3 N_2(X)\big]=0 .
\end{split}
\tag{6}
\]
It has degree at most seven. This formula is valid even at \(W(X)=0\) in residue, where it can be tautological; do not cancel that factor. To prove it, in characteristic zero take \(S_4=7R_4\) and \(B_{\rm pr}=7J[xp_2]\) before doubling coordinates. Use their consistently rescaled versions after doubling, so \(B_{\rm pr}\) still reduces to \(x^7\). The cubic \(S_4/x\) is the quadratic interpolation of its three proper predecessor values plus \(\gamma W\). That quadratic has integral coefficients with residue \(N_2\). The exact fourth read gives
\[
       \gamma W(d)=-Z B_{\rm pr}(d)/d-N_{2,\rm exact}(d).
\]
For this argument in doubled coordinates \(Z=(d-\rho)/P_4(d)\) denotes the scaled ratio. Thus \(W(d)S_4\) has integral coefficients even if \(\gamma\) has a pole. Multiply the exact pole equation \(A_d(\rho)S_4(\rho)-B_{\rm pr}(\rho)R_3(\rho)=0\) by \(W(d)\) **before** reduction. Evaluating at the reduced pole 1 and clearing the unit \((X-1)^3\) gives (6). This uses the zero actual pole diagonal proved in the Hermite source, not a fourth-diagonal or Vandermonde assumption at a repeated \(d\) residue.

In a field component, compute \(\gcd(F_4,N,B,H)\) as a polynomial in \(X\), reducing by \(F_4\) if helpful. Strip only the complete power of \(X-1\) from the gcd to enforce this branch's unit hypothesis. The constant of \(F_4\) already enforces \(X\ne0\). A remaining polynomial of positive degree represents open actual-label residues; do not drop a repeated factor or assume the \(X\) field is the same as that of \(u,k\).

## 4. Collision \(X=1\): finite-part and Hermite tests instead

Retain this branch separately; (4)–(6) are **not** imposed here. Use \(F_4(1)=0\), and use \(V(1)\ne0\) only because the [collision-depth theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-collision-depth/README.md) proved that the actual fourth diagonal is a unit. The ratio \(Z\) is integral, with residue
\[
          Z_0=\frac{\mu_0 L(1)}{V(1)^2 W_0},
\]
obtained from the exact late-origin equation after doubling. \(Z_0=0\) is allowed. The grade-five condition is \(I_1(1)+Z_0 A_1(1)=0\), which needs no division by \(A_1(1)\). Set
\[
 S_{\rm coll}(x)=x\left(N_2(x)+
           \frac{-Z_0-N_2(1)}{W(1)}W(x)\right),\qquad R_{\rm coll}(x)=x I_1(x).
\]
The exact monic double-root division in the Hermite theorem now gives the second test
\[
                  A_1(1)S_{\rm coll}'(1)-R_{\rm coll}'(1)=0 .
\tag{7}
\]
No collision ratio, diagonal, primitive or marked polynomial is divided except the expressly earned units \(V(1),W(1),W_0\). Whether or not (7) rejects a fiber is decided by exact arithmetic, not assumed.

## 5. Bounded execution plan, not execution authority

* **Gate A, ground-only.** Produce the \(7\)-by-\(7\) Sylvester determinant using exact \(\mathbb F_7[u]\) arithmetic; an ordered subset determinant has at most \(7\cdot2^6=448\) signed transitions. Check the degree cap and nonzero specialization above, factor the resulting nonzero ground polynomial of degree at most 32, and verify every irreducible factor by modular Frobenius and every multiplicity by literal product equality up to the reported scalar. Report full factors and all guards they hit. A failed determinant, factorization check, or degree cap is a diagnostic. A nonzero constant determinant would leave no ground factors. No field extension or fourth tests are part of Gate A. Suggested single-run cap: 15 seconds.
* **Gate B, after separately checked Gate A.** For each ground irreducible factor \(f\) not removed by the stated \(u\) guards, use \(K=\mathbb F_7[u]/(f)\), of degree at most 32. Take \(g=\gcd(F,G)\) in \(K[k]\). The \(G\)-leader is an actual unit in this stage, so \(\deg g\le4\) even for a degree-deficient \(F\). Preserve multiplicities in the ledger; to test underlying roots the monic radical is \(g/\gcd(g,g')\), since nonzero multiplicities here are at most four and \(7>4\). There is no scan of elements of \(K\) or its extensions. Use the squarefree product algebra \(K[k]/(\operatorname{rad}g)\), **not** presumed a field. For any coefficient before inversion or a polynomial leading-pivot operation, use a gcd with its current defining factor in \(K[k]\). If that gcd is 1 the coefficient is invertible; if it is the full factor the coefficient is zero there; otherwise split and continue on both coprime factors. Discard a zero-guard part only for the explicitly proved ingress units in §§1–4. A zero test that is not such a guard must instead retain its branch. Track the actual nonzero constant of \(F_4\) on every admissible component.
* **Coverage and verification.** Across all retained factors the aggregate base times secondary quotient dimension is at most \(4\cdot32=128\), with no added irreducible extension beyond the base \(K\). A single base fiber has at most three proper splits of its secondary squarefree modulus. Exact residue polynomials in \(X\) have degrees at most seven. Verify interpolation by multiplying back (3), verify each monic gcd with exact divisibility and a checked Bézout witness, verify each split by exact product, and return every surviving noncollision polynomial and collision factor. Suggested Gate B cap: a single 30-second, one-process run, no retries. A failed cap or guard not among the proved units invalidates coverage, and stops. Algebraic residues of arbitrary degree are covered if all gates pass: every actual \(u\) lies in a ground factor, every actual \(k\) in a covered secondary factor, and every actual \(d\) is either the manifest collision or a root of the noncollision gcd over an algebraic closure. No choice of real ordering or embedding is needed.

This plan has no observed factor degree census or exclusion. The two numerical gates must be independently authorized and reviewed before execution.
