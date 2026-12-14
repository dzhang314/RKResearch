# The centered strict SDIRK10 dirty quartic cannot have an odd linear-in-defect coefficient

**Theorem.** Take a fifteen-stage strict SDIRK tableau of rooted-tree order at least ten over a characteristic-zero field, with exactly one zero quadratic stage defect. Suppose its clean abscissa is \(1/2\). In the canonical dirty quartic of the [singleton reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md), the coefficient of the linear defect term cannot be odd in the centered clock \(Y=2c-1\).

This hypothesis does **not** assume reflection of the point set, output weights, the global septic, or either physical half. As corollaries, opposite-sign reflection cannot preserve even the unordered set of dirty pairs, and no fixed-scale reflection can exchange the two seven-dirty halves. Same-sign reflection of just the unordered union is not excluded. This is a scoped written proof with exact arithmetic, not a Lean certificate or a change to the unrestricted real interval 15–17.

## 1. The first three rows leave finitely many openings

Use \(X=c/\gamma-1,\ Z=2g/\gamma^2,\ Y=\Gamma+\ell X\), where \(\gamma=32/225,\ \Gamma=-161/225,\ \ell=64/225\). The odd-coefficient hypothesis gives exactly
\[
       P(Y,Z)=r(Y)-K YZ-QZ^2,\qquad
       r(Y)=Y^4-\tfrac{10}{9}Y^2+\tfrac5{21},\qquad Q\ne0 .
\tag{1}
\]
We use only this quartic in the chronological obstruction. In particular no equation for the clean point's physical position is used beyond the singleton reduction's guarantee that the first five defects are nonzero.

Let \(u=X_2\ne0,\ h=1+2u-u^2\ne0\). The actual first two pairs in \((X,Z)\) are \((0,1),(u,h)\). In the star opening \(X_3=2-u,\ Z_3=h\); the arithmetic opening has \(X_3=2u\) and \(Z_3=h(4u^3-12u^2+3u+2)/d\), with \(d=u^3-4u^2-u+2\ne0\). The first two pairs determine
\[
 y_2=\Gamma+\ell u,\qquad
 K=\frac{r(y_2)-h^2r(\Gamma)}{y_2h-\Gamma h^2},\qquad
 Q=r(\Gamma)-\Gamma K .
\tag{2}
\]
The only further denominator case \(u=386/161\) gives a nonzero numerator and is excluded by the exact check. Inserting the third pair in (1) gives \(G_{\rm s}(u)=0\) or \(G_{\rm a}(u)=0\), respectively, with
\[
\begin{aligned}
G_{\rm s}(u)={}&55252537u^2-110505074u-610305620,\\
G_{\rm a}(u)={}&7072324736u^8-110626061835u^7+536495264373u^6-840757056076u^5\\
             &-606798801579u^4+2652244245972u^3-1476448114816u^2\\
             &-375102334800u+309631590000 .
\end{aligned}\tag{3}
\]
The code checks the rational factorizations. The discarded factors correspond to excluded denominators or repeated opening pairs: \(u=1,2\) in the star and \(u=0\) in the arithmetic opening.

## 2. The fourth row lies on a cubic above each possible opening

Let \(f(X)=1+\alpha X+\beta X^2\) interpolate the first three defects, \(J_{-1}\) integrate from \(-1\), and set
\[
 \Delta=Z-f(X),\qquad j=(J_{-1}-I)f,\qquad
 \eta=X/h-\alpha/2-\tfrac{\beta}{3}(X-1+X/h),\qquad N=A/\gamma-I .
\tag{4}
\]
As usual, polynomials under \(N\) denote evaluated columns. From the shared actual primitive formulas of the singleton reduction, \(N\Delta=\eta Z-j\). In the star \(f=1+2X-X^2\); otherwise its coefficients are
\(\alpha=2(u-2)(u^2+u-1)/d,\ \beta=-(u-2)(u-1)^2/d\).

Since \(\Delta\) vanishes at the three opening pairs, \(N\Delta=0\) through row four. Hence
\[
                        r(Y)\eta^2-KYj\eta-Qj^2=0
\tag{5}
\]
there. Remove the three linear factors for the opening clocks in (5) to obtain the fourth-clock cubic. Repeating an opening abscissa is impossible: \(\eta\) is nonzero at each by the unit check, so the defect would repeat too. Over the entire quotient by the gap polynomial and the fourth-clock cubic, the replay checks that the cubic has unit leading coefficient and that \(\eta\), \(Z_4=j(X_4)/\eta(X_4)\), and \(\Delta_4\) are units. Thus all four pair evaluations on \(\operatorname{span}\{1,X,X^2,Z\}\) are independent.

## 3. Two genuine grade-four primitives leave no fifth pair

Use the same interpolation at the first four pairs for both inputs \(H=XZ,\ X^3\). Write \(H_4\) for its interpolant on \(1,X,X^2,Z\): start with the quadratic interpolant of \(H\) on the opening clocks, then correct its fourth value by a multiple of \(\Delta\). Thus through row five we have \(NH=NH_4\). Apply \(N\) to \(H_4\) using the actual formulas on \(1,X,X^2,Z\) in the singleton reduction.

The two columns
\[
 (I+N)(XZ),\qquad (I+N)X^3-J_{-1}X^3
\tag{6}
\]
are genuine pure grade-four columns. Their quotients by \(Z\) belong to \(\operatorname{span}\{1,X,X^2,Z\}\), since \(F_4=\operatorname{diag}(\mathbf Z)E_2\). Find each quotient by interpolating at the four known pairs, where \(Z\) is a unit. Subtracting \(Z\) times that interpolant from the expression (6), using \(NH_4\) for \(NH\), gives two polynomials \(D_1,D_2\) of weight at most four that must vanish at row five. This uses the same primitive and interpolation in both opening branches.

To test a new clock, reduce each \(D_i\) to \(F_i(X)+Z L_i(X)\) modulo \(P\) and take its polynomial norm along (1):
\[
                 F_i^2-(KY/Q)F_i L_i-(r(Y)/Q)L_i^2 .
\tag{7}
\]
Each norm has degree at most eight and vanishes at the four known clocks. Remove those four factors; the remaining quartics have unit padded resultant in the full opening/fourth-clock quotient. Thus no new clock is possible. At an old clock the only way to avoid repeating the pair is to take the other defect value \(-KY/Q-Z_i\) of the quadratic \(P\). The check tests \(D_1\) there and finds a unit at all four old clocks. This closes the repeated-clock case without requiring distinct numerical abscissae elsewhere.

## 4. Consequences for reflection

Suppose a single map \((c,g)\mapsto(1-c,\tau g)\) with \(\tau\ne0\) preserves the unordered dirty set. It preserves the line of its unique quartic relation. Comparison of the monic trace \(r=L_5/(x-a)\) with its reflection yields \(a=1/2\) by the sum of the retained roots. Comparison of the nonzero squared-defect coefficient then gives \(\tau^2=1\). When \(\tau=-1\), the linear-in-defect coefficient is odd in \(Y\), so the theorem forbids even this unordered symmetry.

For \(\tau=+1\), the reduced septic \(T=S+ZD\) changes sign under reflection. Indeed a reflected septic differs from a scalar multiple of \(T\) by a multiple of \(P\) by the filtered ideal of the singleton reduction; the latter term is zero by defect degree. The scalar is \(-1\), since the orthogonal cubic trace modulo \(r\) is odd about \(a\). Thus \(T(0,Z)=0\) in \(Y\)-coordinates. At \(Y=0\) the nonzero roots of \(P(0,Z)\) are therefore fixed dirty pairs of the complete intersection. Since all dirty pairs are distinct, this is incompatible with the reflection **exchanging the two half sets** on either side of the clean eighth stage. It need not violate reflection of the union alone.

The half-exchange corollary requires neither index-by-index matching within the halves nor symmetry of the full weighted-transpose tableau; it is stronger than an exclusion of such full tableau symmetry. It requires a single fixed scale exchanging both sets, not a one-way fit with a different return scale.

## Exact replay

Use Python 3 with SymPy (tested with 1.14.0). Run `sha256sum -c SHA256SUMS`, `python3 ../../tools/verify-inputs-v1.py .` and `python3 -B check.py | diff - exact-replay.log`.

The checker verifies (2)–(3) over the rationals first. At primes 269 and 313 independently it works modulo the entire gap polynomial and fourth-clock cubic, not a list of rational or real roots. An inverse in the latter quotient is checked by its multiplication matrix over the gap quotient; the matrix determinant is tested coprime to the gap polynomial. This tests the actual alternate defects and the padded Sylvester determinant of the two remaining norms, including any possible degree drop. The gap polynomial has unit leading coefficient at both primes, as does (5) after its known factors are removed. Thus any characteristic-zero gap and fourth clock are locally integral after solving the monic equations, and all denominator and nonzero guards lift. If a fifth clock or alternate defect existed over characteristic zero, the resultant or checked value would vanish before reduction. No unknown fifth pair is reduced, and no modular search over possible stage coefficients is used.
