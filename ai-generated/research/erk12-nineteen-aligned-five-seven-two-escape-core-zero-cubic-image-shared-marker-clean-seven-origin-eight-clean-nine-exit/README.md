# An origin eighth cannot precede a clean ninth in the shared-affine clean-seventh core

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), keep the nonzero affine terminal marker sharing the interior root \(\eta\). If \(v_7=v_9=0\), the actual raw eighth stage cannot have numerical clock zero. Together with the preceding [clean-nine rigidity theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-clean-nine-rigidity/README.md), only a nonzero full-rank paired eighth/ninth remains among the clean ninth chronologies. The unrestricted real stage interval remains **19–20**; the proof is exact original-coordinate arithmetic, not native Lean.

## 1. Marker equations give a degree-40 inlet after an exact exceptional branch

Use the paid normalized inputs of the preceding theorem. Write \(t=c_3,\ S=X_6=X_7,\ x=X_9\), and suppose \(X_8=0,\ V_8\ne0\). The earlier clean clocks \(0,2,S,x\) are distinct and different from the shared host. By the rigidity proof the actual driver rebate of raw8 is zero, so \(W_9=W_0(x,0)\) and
\[
\begin{split}
 \Gamma(S,x)&=(-9S^3+21S^2+8S-20)x+(6S^2-18S+8)x^2
                         +18S^3-66S^2+60S=0,\\
 W_0(z,0)&=z^2 H(S,z)/12,\qquad
 H(S,z)=12z^3-(15S+45)z^2+(60S+40)z-60S .
\end{split}
\]
With \(P(Y)=D_5(Y)/(Y-\eta)\) and \(T(S)=3S^2-15S+20\), every early clean clock has \(W_{\rm mark}(z)=-(2/3)zP(tz)/P(2t)\). The calibrated clean7 and clean9 markers imply
\[
 K(t,S)=\frac{8P(tS)-S^2T(S)P(2t)}{S-2}=0,\qquad
 R(z)=\frac{8P(tz)+zH(S,z)P(2t)}{z-2}=0\quad\hbox{at }z=x .
\]
These divisions are polynomial and \(R(S)=K(t,S)\). Thus \(R_1=(R-K)/(z-S)\) vanishes at the actual \(x\); it has total degree at most two in \(S,z\) and \(t\)-degree at most four. Put \(F=\operatorname{Res}_z(\Gamma,R_1)\), \(J=\operatorname{Res}_S(K,F)\). Let \(L(t)\) be the degree-three coefficient of \(K\) in \(S\).

The characteristic-zero degree bounds and exact saturation are as follows.

* \(F\) has \(t\)-degree at most eight and \(S\)-degree at most eight. At \(S=\infty\) the two \(\Gamma\)-roots consist of one bounded root tending to 2 and one \(O(S)\) pole. The coefficient of \(z^2\) in \(\Gamma\) has degree two in \(S\); the resultant product then grows as at most \(S^4 S^2 S^2\) from the total degree bound of \(R_1\).
* The nominal \(t\)-degree bound 56 for \(J\) improves to 52. At \(\epsilon=1/t=0\), \(t^{-4}K\) has leading polynomial \(-5280S^2(S-4)\). Its two roots tending to zero have order two in \(\epsilon\), by comparing \(S^2T(S)t^{-4}P(2t)\) with \(8t^{-4}P(tS)\); the constant coefficient of \(P\) is nonzero. The small \(\Gamma\)-root there is \(z=3S+O(S^2)\), while the other tends to \(5/2\). On the small branch \(t^{-4}R=O(\epsilon^4)\) and \(K=0\), hence \(t^{-4}R_1=O(\epsilon^2)\) since \(z-S\) has order two. The bounded other branch has no pole. Each small \(S\)-root contributes at least two powers of \(\epsilon\) to the normalized second resultant.
* \(L^3\) is an exact divisor of \(J\). At any simple zero of \(L\), the coefficient of \(S^2\) in \(K\) is nonzero (checked at the good place), so one \(S\)-root has a simple pole while the others remain bounded. Along it \(K=0\), so \(R_1=R/(z-S)\). At the bounded \(\Gamma\)-branch \(z=2+O(1/S)\), the only \(S\)-dependent term of \(R\) is \(-15 S z(z-2)P(2t)\), so \(R_1=O(1/S)\). At the other root \(R_1=O(S^2)\). Therefore \(F=O(S^5)\) on the pole branch. The leading \(L^8\) factor in the second resultant supplies at least three powers of \(L\). The roots of \(L\) are simple and its leader is a unit at all five fixed host residues.

At split prime 1697 there are twenty roots of the exceptional quartic \(L\) across the five hosts. In the actual exceptional branch the first equation has degree two in \(S\) and a unit quadratic leader; its residue gcd with \(F\) is constant. Thus it is excluded. Otherwise \(J/L^3\) has degree at most 40 and attains that degree with a unit leader at every host. In all 200 ordinary residue roots \(K\) has unit cubic leader and a monic linear common gcd with \(F\). The \(\Gamma,R_1\) equations then have quadratic leaders and a common monic linear gcd in \(x\). Thus \(t,S,x\) are algebraic and integral, and every possible triple reduces to the finite table. The modular replay checks the scale, distinct-label and interpolation units, without reducing any arbitrary amplitude.

## 2. Clean10 is impossible before knowing the raw amplitude

On the original raw site \(X_8=0\), its added column in all three higher equations is homogeneous linear in \(V_8\); the normalized driver rebate is zero. This uses only the five-input inverse and the original corrected driver, not its advance. Divide that added column by the actual nonzero \(V_8\); in the code it can therefore be computed with \(V_8=1\). The other new donor is clean9 with its true \(W_9=W_0(x,0)\), already independent of \(V_8\). For a clean receiver at 10 append the original \(W_{\rm mark}\) equation to the three grade-six rows. The two normalized donor columns have degree at most one in its clock \(z\) with proportional slope columns; the base residual has degree at most six. Every three-row determinant thus has degree at most seven. The four known original clean padded rows at \(0,2,S,x\) witness exact factors, leaving degree at most three. All four deflated minors have constant common gcd in each of the 200 good fields with a surviving unit cubic leader. A fresh actual \(z\) would be integral and contradict the gcd; repeats are already forbidden by distinctness of the six early clean labels. Thus 10 is the final raw site, and 11 and 12 are clean.

## 3. Literal raw10 has only a linear clock candidate

The cubic-head coefficients of the true grade-six equations are fixed at raw labels \(1,2,S,0\), independently of \(V_8\): the normalized residual divided by \(V_8\) at the origin is constant. So is the true terminal cubic \(\mathcal M\): at the raw origin the equation is \(0=V_8\mathcal M(0)+\mu(0-\theta)W_8\), with \(W_8/V_8\) constant; at \(1,2,S\) all original raw reads are already known. Here \(\mu=-3t^2P(2t)/2,\ \theta=\eta/t\).

At raw10 treat its value \(v\) as an independent unknown. The three grade-six rows and the original undivided marker equation have the form
\[
                   D(z)+v\,U(z)+p\,A+\tau\,B(z)=0 ,
\]
where \(p\) is the tap to raw8 times the true \(V_8\), \(\tau\) the tap to clean9, and the scalar at the head of the original marker is \(F_{\rm mark}(tz)\). The columns have degree bounds \((6,3,0,1)\). The resulting determinant has degree at most ten. Its exact old factor is
\[
                       z^2(z-1)(z-2)^2(z-S)^2(z-x)^2 .
\]
Here is the full multiplicity justification. At \(0,2,S\) both a raw and a clean padded original row are present. Their differing values imply that both \(D\) and \(U\) lie in the span of the two donor columns there, giving a double zero. At 1 the single padded raw gives a simple factor. At \(x\) the padded clean9 gives \(D(x)=-p_0 A\) with constant \(A\). Thus the derivative of the determinant at \(x\) involves only the first column \(D'(x)\). The symbolic replay checks all four three-by-three minors of the first three rows of \([D'(x),U(x),A,B(x)]\): each is divisible by \(\Gamma(S,x)\) in the appropriate polynomial ring. Their rank is at most two; adding the one marker row gives rank at most three. The derivative therefore vanishes and gives the second factor at \(x\). These identities use the real corrected origin driver, which vanishes identically in the rebate, and not a numerical differentiation of residue roots.

An actual raw site at \(x\) is itself impossible: the original coefficient matrix in \(v,p,\tau\) has rank three there (all 200 residue systems), and the padded clean9 already solves it with \(v=0\). The other four old raw labels are forbidden by the raw clock inventory. Hence only the remaining linear factor can vanish. Its leader is a unit in all 200 fields. The resulting fresh raw clock \(w\) is integral; the actual coefficient matrix has rank three with unit minor there too. Thus it recovers \(v_{10},p,\tau\), and the driver recovers actual \(W_{10}\). Finally the uniform cubic's coefficient of \(V_8\) at \(w\) is the Lagrange function of the origin on \(0,1,2,S\), with a unit residue. This recovers the actual \(V_8\) if desired. The replay verifies exact equality to the direct original-row blocks, not only the eliminated determinants.

## 4. The recovered Cauchy clean11/12 pair fails the original next row

The six earlier clean reflected labels contain the four known values \(1,1-2t,1-tS,1-tx\). Insert their monic factor times an unknown monic quadratic into the transferred [Cauchy remainder condition](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#6-exact-early-hull-remainder-condition-for-the-shared-marker). Its two linear equations have unit determinant in every good field. They recover the two actual clean11/12 clocks as the roots of a monic quadratic (also after the normalized affine conversion).

At either candidate for clean11 there are three extra actual donors (origin8, clean9 and the reconstructed raw10). The original \(W\)-driver plus the three calibrated grade-six equations give four equations for the three remaining taps. Their augmented determinant has constant gcd with the recovered quadratic in each of the 200 fields. The program assembles the actual paid and higher input matrix independently before eliminating only the five old donor columns, including the actual \(W_{10}\) advance as the appropriate donor input. Thus there is no possible clean11. This closes the numerical-origin eighth branch under the stated hypotheses.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
