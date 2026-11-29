# Finite full arithmetic tableaux: the first three true shape rows have rank two

Every strict ten-stage order-eight SDIRK method on the [entire genuine arithmetic, mixed-quintic, quadratic-reverse silent-eighth chart](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md) lies in a finite set of full tableaux over each characteristic-zero embedding. There are at most **569,120 actual tableaux per fixed literal head and rear embedding**, hence at most 3,414,720 across the two head and three rear choices. These are counting upper bounds for this chart, not numbers of solutions. The real stage interval remains **10–11**.

The chart, physical chronology and true gauges are exactly as in the linked clock theorem: first is the only defective quadratic row; first and eighth have zero ordinary weight, only the first is also reverse-silent; physical clocks 2–10 are distinct. Fifth is an actual nonzero amplitude; ordinary shared holes at sixth or seventh are allowed. No chosen terminal rank minor is assumed nonzero. In fact the new rank result uses only the three true terminal/cofactor rows \(W_0,W_1,W_2\), the nonzero fourth calibration \(D\), and the physical head/tail gaps. It does not require a fifth Gaussian exclusion, a fifth slope choice or the fourth terminal derivative.

## Four original rank projections

For rows \(W_i,W_j\), let \(M_{ij}^{kl}\) denote their two-by-two minor on shape columns \(k,l\), zero-based. Rank at most one would annihilate all of them. Use the genuine gauges in order
\[
 U=(\gamma,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H_4(s),D(\gamma,s)).
\]
These are nonzero by actual strictness, distinctness, the [fourth-hole exclusion](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md) and the [two physical fourth tap residuals](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md), whose gcd is one. Each polynomial division below is source-verified by multiplication in \(K[\gamma,s,z]\), \(K=\mathbb Q(t,u)\).

Use \(a_0=M_{01}^{01},b_0=M_{01}^{02},c_0=M_{01}^{12}\) unscaled; reduce \(e_0=M_{02}^{01}\) and \(i_0=M_{02}^{12}\) each by exponents \((3,2,2,1,1,0,0,1)\); reduce \(f_0=M_{12}^{01}\) by \((3,2,2,0,0,1,1,0,1)\). Trailing omitted entries are zero. All six have literal ratio degree two. Take the four fixed (2,2) \(z\)-Sylvesters of \((b_0,c_0),(a_0,e_0),(a_0,f_0),(c_0,i_0)\) and divide by the gauge exponents printed in `exact-replay.txt`. Call the results \(F,G,H,I\); their \((\gamma,s)\) bidegrees are **(28,7),(31,6),(31,6),(35,12)**. At any true rank loss all four vanish, including if some input is null or drops degree at the point. The successive fixed \(s\)-Sylvesters
\[
  A=\operatorname{Res}^{(7,6)}_s(F,G),\quad
  B=\operatorname{Res}^{(7,6)}_s(F,H),\quad
  C=\operatorname{Res}^{(7,12)}_s(F,I)
\]
have \(\gamma\)-degree bounds 385, 385, 581 by multihomogeneity. Each achieves its bound at both degree-preserving test places, hence in characteristic zero.

## Two genuinely lifted factors, used on the correct branches

**Strict diagonal.** At \(\gamma=0\), construct the original 13-by-13 Sylvester for \((F,G)\) over \(K[[\gamma]]/(\gamma^{13})\). Whenever the constant coefficient of an entry is a unit, swap it into the pivot position, verify its Newton inverse to the current precision, and take its Schur complement. These operations preserve determinant valuation. If the remaining block of size \(k\) has zero constant term entrywise, all of its entries in the actual power-series lift are multiples of \(\gamma\); extracting one \(\gamma\) per row contributes \(k\) and loses one digit of precision. The successive such blocks have sizes \(2,2,2,1,1,1,1,1,1\). The available precision is positive at every extraction; cumulative valuation is 12. Thus \(\gamma^{12}\mid A\) in the **original** \(K[\gamma]\), not merely in a residue. Since actual \(\gamma\ne0\), \(A'=A/\gamma^{12}\) is necessary.

**Affine terminal law.** Through the two literal head values form
\[
 \widehat L(e)=\frac{(b-e)L_4(a)/h_a+(e-a)L_4(b)/h_b}{B-A},\qquad
 P_9=\operatorname{monic}\bigl(k\widehat L(c)L_4(x)-2\widehat L(x)L_4(c)\bigr).
\]
This is a monic degree-nine polynomial. Its reduction retains degree and is squarefree, hence so is the characteristic-zero polynomial. Do not assume irreducibility. In the source algebra \(K[\gamma]/P_9\), a checked polynomial inverse makes \(d=D/\operatorname{lc}_s(D)\) monic quadratic. Two genuine coefficientwise identities are verified there:
\[
       F=d F_5,\qquad I=d I_9,
       \qquad \deg_s F_5=5,\quad \deg_s I_9=9.
\]
On every irreducible characteristic-zero component of \(P_9\) these identities give rank defect at least two for the fixed (7,12) Sylvester. In its multiplication-kernel description, \((I_9,-F_5)\) and its multiple by \(s\) lie in the required multiplier spaces (degrees less than 12 and 7). They are independent if the pair is nonzero, and the zero pair makes the entire Sylvester zero. Over the local DVR of each irreducible factor the determinant consequently has valuation at least two (unit row/column pivots leave a block of size at least two divisible by the uniformizer). Squarefreeness gives \(P_9^2\mid C\) in \(K[\gamma]\). Only **off** \(P_9=0\) may \(C'=C/P_9^2\) be used.

**Regular case.** Degree-373 \(A'\), degree-385 \(B\) and degree-563 \(C'\) would all vanish. At the two original-field places \((p,t,u)=(1129,203,238),(1783,79,191)\), the first retains its full degree with leading coefficients 361 and 1408, respectively; \(B+C'\) retains degree 563. The full Bézout identity for \(A'\) and the remainder of \(B+C'\) is one at each place. The fixed-size resultant upstairs is therefore not zero. No unknown physical root, branch or pointwise pivot is assumed to remain a unit on reduction.

**Exceptional case.** At any actual root of \(P_9\), \(d\) is nonzero because the true \(D\ne0\) and its leading coefficient is certified invertible on the entire algebra. Rank loss would force \(F_5=I_9=0\). Specialize the fixed **(5,9)** fourth Sylvester before reducing its determinant modulo \(P_9\). Its gamma residue has degree eight and is coprime to the full degree-nine polynomial at both places. The norm is therefore nonzero in characteristic zero; no fiber of any irreducible component can contain a common fourth. The two polynomial identities and divided determinant, not a modular gcd suggesting a physical factor, prove the exclusion. The capped grades are valid even where a further pointwise leading coefficient drops.

## What exactly the factor of two counts

The true normalised vector \((1,\rho,\eta)\) lies in the kernel, so rank is at most two; the preceding exclusions prove it is **exactly two**. For each of the at most 284,560 clock/ratio quadruples, the monic quintic \(S\) is unique: a one-dimensional kernel has at most one vector with first coordinate one. The three calibrated physical heads fix \(F=\Delta T\). The four signed cofactor pegs fix its cubic \(R_*\). By the [original signed-cofactor identity](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-tail-loss/README.md) and its [normalised finite-tableau bridge](../sdirk-eight-silent-eighth-entire-star-finite/README.md#from-clocks-to-the-actual-tableau), the combination \(\mathcal V F^2L_4+S R_*\) is a **nonzero scalar** times the genuine monic ordinary nodal polynomial \(D_8\): that scale is \(\mathcal V\Delta^2\eta/(2800\mu)\ne0\). Its monic normalization therefore fixes \(D_8\) uniquely.

Six of its distinct roots already have their assigned physical indices: **2,3,4,5,9,10**, at \(a,b,q,q_5,c,x\). Removing those six factors leaves a prescribed **monic quadratic**. Its remaining two roots would have to be distinct and would have to be assigned to **physical 6 and 7**. There are at most **two ordered assignments**; if the quadratic does not have the required distinct roots in the selected real or coefficient field, there are none. First is \(\gamma\) and the silent eighth is \(2c-x\), so all ten clocks are fixed after this assignment. Ordinary quadrature weights are fixed by the eight-node Vandermonde; the signed reverse weights and scales are fixed by the same physical reads as in the cited bridge. The [stage-ordered matrix rigidity proof](../sdirk-eight-silent-eighth-single-hole-clocks-finite/README.md) uses the four forward moments, three backward rows and the paid \(b^\mathsf T C^2 A c^{\odot4}=1/40\) tree. For these fixed weights and ordered clocks it permits **at most one actual matrix**, without a positivity or nonzero shared-sixth assumption. Thus \(284,560\times2=569,120\), not 284,560 arbitrary rational approximants or an extra two-valued scale. The base has at most six embedding pairs \((t,u)\).

Run `python3 rank_arithmetic.py` and `python3 direct_rank.py` with python-flint 0.9.0. `--graph DIR` overrides the original graph source directory. The independent replay reconstructs the three terminal rows from 640 actual-coordinate scalar samples at 1783 and verifies both complete certificate digests. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/SDIRK8EntireArithmeticTableauFinite.lean) checks the degree-bearing two Bézout identities and integer caps on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1; the geometry, coefficient-algebra identities, local valuation argument and tableau bridge are source-level.
