# Early, all-scale rank conditions for the degree-five paired numerator

In the guarded degree-five paired frame, the lower-rank exception $\lambda\mid\Gamma$ is determined by five **already paid** proper heights. It does not require isolating any late receiver, a signed weight solve, or a choice of eighth. The proof gives exact rank clearance for both nonpolar old pairs and either of two fixed first-six banks, for every nonzero real scale. It makes no statement about existence of a legacy or moved scalar rule at any given scale.

## Early polynomial test

On the original first six normalized rows, let $y_i$, $1\le i\le5$, be the five distinct proper clocks and $g_i$ their live heights. Let $L_5=\prod_i(Y-y_i)$. The two testing hypotheses are a genuine quadratic $\lambda=1+sY+qY^2$ with $q\ne0$ and $\lambda(y_i)\ne0$ at all five. In a true attached scalar frame the [paired numerator](../dirk14-diffuse-d2-direct-signed-degree-five-quartic/README.md) satisfies $\Gamma(\eta y_i)=p_\star(\eta y_i)\lambda(y_i)/g_i$, and $\Gamma$ has degree four. Write $R\in P_4$ for the interpolation of $p_\star(\eta y_i)/g_i$. It follows by five-point uniqueness that
$$
 \Gamma(\eta Y)=\operatorname{rem}(\lambda R,L_5).
$$
Because $\lambda$ is coprime to $L_5$, if $\lambda$ divides that remainder then it divides the quotient of $\lambda R$ by $L_5$. This quotient has degree at most one, so it must be zero. Conversely $\deg R\le2$ means the product has degree at most four and is its own remainder. Thus
$$
 \lambda\mid\Gamma(\eta Y)\quad\Longleftrightarrow\quad
 [Y^4]R=[Y^3]R=0 .
$$
In particular one can compute the actual remainder pair for the projective condition from these five early heights alone. For example, the quotient by $L_5$ is $q R_4 Y+sR_4+q(R_3+R_4\sum_i y_i)$; reduce its negative product with $L_5$ modulo $\lambda$.

## Two degree-four polynomials in the scale

Let $p_\star(X)=\sum_{m=1}^5 p_m X^m$ be the canonical monic degree-five paired input, with its true zero constant term. Write $\omega_i=1/(g_i L_5'(y_i))$. Cardinal interpolation gives the actual leading coefficients as
$$
 [Y^4]R=\eta F_0(\eta),\quad
 [Y^3]R+\Big(\sum_i y_i\Big)[Y^4]R=\eta F_1(\eta),\quad
 F_j(\eta)=\sum_{m=1}^5 p_m\eta^{m-1}\sum_i\omega_i y_i^{m+j}.
$$
This uses no weights on unseen stages. The monic common-root test for the possible rank drop is now just the two quartics $F_0,F_1$; $\eta=0$ was never a physical candidate. A simultaneous coefficient zero would make their eight-by-eight Sylvester determinant zero. A nonzero determinant excludes every common complex root, in particular the real scale exception.

The executable checks both literal first-six banks (the original algebraic one and the positive-derivative move $t_6=39/5$), at both exact real nonpolar unordered old pairs. The polynomial construction of $p_\star$ is unchanged upon swapping the pair since the live $J_5/J_6$ ratios are equal. The four determinants, for the script's stated row ordering and increasing pair sum within each head choice, lie in
$$
 (-3.503,-3.502)10^8,\quad (-8.734,-8.732)10^9,\quad
 (-1.257,-1.256)10^9,\quad (-3.550,-3.549)10^{10}.
$$
The two quartic leading coefficients are also live in all cases. Thus all further actual seventh/eighth extensions of either fixed six, with either paid degree-five old pair and the guarded original signed cardinal and cofactor rules, satisfy $\Gamma\bmod\lambda\ne0$. The individual linear coefficient is not claimed nonzero. Using the rank-safe projective debt handles that possible rotation. The previous exact positive-eight sample also independently replays the actual early quotient against the full scalar hull.

## Replay

Use SymPy and Python FLINT 0.9.0:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
