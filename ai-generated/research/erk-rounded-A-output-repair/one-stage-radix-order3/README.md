# One-stage radix-ring order-three correction

Status: independently audited written proof and exact arithmetic replay (PASS); not native Lean. This is an unrestricted-mantissa density theorem, not a same-\(q\)-digit approximation rate. No ODE solves.

The fixed-support minimal-stage obstruction in the companion note does not rule out a small increase in the number of stages. In fact, a single extra explicit stage always suffices, even when the appended row itself must tend to zero. This improves the general fixed integer-profile library's three appended stages at order three, using joint changes of old coefficients and elementary congruences rather than output-only correction.

**Theorem.** Let \(B\) be any integer divisible by six, and \(R_B=\mathbb Z[1/B]\). Every real explicit RK tableau of order at least three is a limit, after padding by one zero-output zero row, of \(R_B\)-coefficient explicit RK tableaux satisfying all order-three conditions. Every originally nonzero coefficient preserves its sign in sufficiently close approximations. The only original zero coefficients that may need to become nonzero are the two output weights \(b_1,b_i\) and one origin tap \(a_{j1}\), for a pair \(1<i<j\) with \(b_j a_{ji}c_i\ne0\) in the nominal tableau. All other original zeros can be kept exactly. Thus in particular the original full-support chart needs no activation of old zeros. No positivity of the appended row or fixed-mantissa bound is asserted. If the original method has exact order three, the approximants have exact order three eventually by continuity of a nonzero order-four residual.

This theorem does not claim that one new stage is always necessary when old zero coefficients may activate. The companion same-support counterexample only excludes a zero-stage-growth approximation with its old support fixed.

## Proof

Write \(A,b,c=A\mathbf1\) for the nominal real coefficients of \(s\) stages. The order equations are
\[
 b^T\mathbf1=1,\quad b^Tc=1/2,\quad b^Tc^2=1/3,
 \quad b^TAc=1/6,                                               \tag{1}
\]
where the square is componentwise. The last condition chooses \(i<j\) such that \(b_j a_{ji}c_i\ne0\); since \(c_1=0\), \(i>1\). In particular rows \(i,j\) both have a nonzero strict tap. Original values will be denoted by a superscript \(*\); unstarred variables below are new coefficients.

We use three elementary properties of \(R_B\). Every real open interval contains elements of \(R_B\), and every residue class modulo a nonzero principal ideal \((M)\) is dense in the reals, since \(M R_B\) is a nonzero scalar multiple of the dense ring. The units are also dense in the positive and negative real half-lines because \(2,3\) are units and generate a dense multiplicative positive subgroup (their logarithm ratio is irrational). Finally \(R_B\) is the localization of \(\mathbb Z\) at the primes dividing \(B\), hence its finitely generated ideals are principal by integer gcd after clearing unit denominators. Each nonzero principal ideal admits a positive integer generator coprime to \(B\); ordinary Bezout and Chinese remaindering apply.

### 1. Fix the other rows and a unit predecessor clock

Approximate all old rows other than \(i,j\) and weights other than \(1,i,j\) by \(R_B\) entries, retaining their original zero supports. Their row sums \(c_k\) are in the ring. Define
\[
 S_1=\tfrac12-\sum_{k\notin\{i,j\}}b_k c_k,\qquad
 S_2=\tfrac13-\sum_{k\notin\{i,j\}}b_k c_k^2 .
\]
The first row has clock zero, so its as-yet-unassigned weight does not matter. Make \(S_1,S_2\) not both zero: if both vanish, some summand \(b_kc_k\ne0\), so a sufficiently small ring change of that existing nonzero weight changes \(S_1\). The row sums here do not depend on the coefficients in rows \(i,j\).

Choose a unit \(x\in R_B\) arbitrarily close to the nonzero \(c_i^*\), avoiding the at most one forbidden value for
\[
                          K=S_2-xS_1\ne0.                     \tag{2}
\]
Set the row sum of row \(i\) to \(x\) exactly: approximate its other coefficients and adjust one original nonzero tap to obtain this sum. Because \(x\to c_i^*\), the tap adjustment tends to zero.

### 2. One extra tiny clock and two coprime output weights

Choose a nonzero tiny unit \(d\) for the appended stage's clock with \((d-x)\) coprime to \((K)\). This is always possible. Write \(M>0\) for the integer generator of \((K)\) coprime to \(B\). Take arbitrarily large \(N\) such that \(B^N\equiv1\bmod M\), and put \(d=2xB^{-N}\). Since \(2,x\) are units, this is a unit; its magnitude tends to zero. For \(M=1\) there is no congruence requirement. Then
\[
                  \Delta=d-x\equiv x\pmod{(K)},
\]
which is invertible modulo \((K)\); for large \(N\), \(\Delta\ne0\). In particular \((K)+(\Delta)=R_B\).

Choose the old row-\(j\) clock \(y=c_j\) and weight \(b_j\) in the following residue classes:
\[
 y\equiv-x\pmod{(\Delta)},\qquad
 b_j\equiv K(2x^2)^{-1}\pmod{(\Delta)},\qquad
 b_j\equiv1\pmod{(K)} .                                        \tag{3}
\]
They exist by the Chinese remainder theorem, and the separate classes for \(y,b_j\) are dense. The unit \(2x^2\) makes the indicated division valid. Equation (3) ensures \(b_j y(y-x)\equiv K\bmod(\Delta)\). Set the appended output weight
\[
                    \beta=\frac{K-b_jy(y-x)}{d(d-x)}
                             \in R_B.                           \tag{4}
\]
The numerator is divisible by \(\Delta\), and \(d\) is a unit. Crucially, \((\beta)+(b_j)=R_B\): any common ideal divisor also divides \(K=d\Delta\beta+b_jy(y-x)\), whereas \(b_j\equiv1\bmod(K)\).

There is no loss of closeness forced by a potentially enormous congruence modulus or very tiny \(d\). To see this, first hold the already selected \(x,K\) fixed. The nominal parameters \(x^*=c_i^*\ne0,\ y^*=c_j^*,\ b_j^*\ne0\) satisfy \(K^*=b_j^*y^*(y^*-x^*)\) by the first two nontrivial moments in (1). For \(x,K\) sufficiently close to their nominal values there is a real pair \((\bar y,\bar b)\) close to \((y^*,b_j^*)\) satisfying
\[
                           \bar b\bar y(\bar y-x)=K.
\]
If \(y^*(y^*-x^*)\ne0\), fix \(\bar y=y^*\) and solve linearly for \(\bar b\). Otherwise \(y^*\) is either zero or \(x^*\), and \(b_j^*(2y^*-x^*)\ne0\); keeping \(\bar b=b_j^*\), the corresponding branch of the quadratic in \(\bar y\) is real and continuous near its nonzero discriminant \((x^*)^2\). These cases exhaust the possibilities. Since \(K\ne0\), this exact pair has both factors of \(\bar y(\bar y-x)\) nonzero.

Now, **after** selecting \(d\), approximate this pair by (3) within an arbitrarily fine tolerance. By continuity its numerator in (4) can be made smaller than any prescribed multiple of \(|d\Delta|\). Thus \(|\beta|\) can be arbitrarily small, while \(y,b_j\) approach their nominal values. No quantitative relation between operand digit lengths and final error is needed. We may make \(\beta\ne0\) if desired by avoiding the single equality for \(b_j\), even choose its sign. Set the actual row sum of row \(j\) to this \(y\) by approximating supported taps and adjusting its original nonzero \(a_{ji}\).

Set the remaining old weight \(b_i\) to
\[
               b_i = \frac{S_1-b_j y-\beta d}{x}\in R_B,       \tag{5}
\]
and then \(b_1=1-\beta-\sum_{k>1}b_k\). The weight \(b_i\) tends to its nominal value by the first-moment equation, and so does \(b_1\) by consistency. Equation (5) enforces the first moment exactly. The second moment is also exact, since it differs from \(x\) times the first moment by (4). All row sums and weights now converge to their zero-padded nominal values, with the only possible old output activations \(b_1,b_i\).

### 3. Repair the chain without changing any row sum

Temporarily give the appended row its single origin tap \(d\), so its \(Ac\) component is zero. At this point let
\[
                      E=\tfrac16-b^T A c
\]
denote the residual of the chain equation for the enlarged tableau. It tends to zero because all coefficients converge to the zero-padded nominal method. Modify the two old row-\(j\) entries \(a_{ji},a_{j1}\) by \(\delta,-\delta\), respectively. Set the appended taps at \(i,1\) to \(v,d-v\). Both changes preserve their row sums. Since \(c_1=0,c_i=x\), the combined change in the chain moment is exactly \(x(b_j\delta+\beta v)\). No other row sum or row's \(Ac\) value changes. Thus solve
\[
                   b_j\delta+\beta v=E/x\quad\text{in } R_B.   \tag{6}
\]
The coprime ideal property from (4) gives one ring solution \((\delta_0,v_0)\) by Bezout. The entire real solution line is \((\delta_0,v_0)+t(\beta,-b_j)\), \(t\in\mathbb R\); ring values \(t\in R_B\) are dense on it. Since \(b_j\) stays bounded away from zero, the real solution \((E/(xb_j),0)\) tends to zero. Choose a ring solution arbitrarily close to it. This proves both \(\delta,v\to0\) and all order-three conditions (1). The added row's entries \(v,d-v\) and weight \(\beta\) all tend to zero, so this is convergence to genuine zero padding. Only the possible previously zero origin tap \(a_{j1}\) was activated, and every originally nonzero coefficient retains its sign eventually. The construction respects strict triangularity since the selected pair had \(1<i<j\), and the appended row is last.

This concludes the theorem without invoking an inverse of a nonunit, a bound on irrational approximation rates, or a generic rank claim. If \(b_1^*,b_i^*,a_{j1}^*\) are already nonzero, every old zero support is preserved. The appended row has at most two nonzero taps, and its clock can have the same sign as \(x\); positivity of all its taps or all new weights is **not** a conclusion.

## Limits of the improvement

The three-row integer-profile library remains the uniform output-only correction mechanism on a fixed matrix, with a simple unit determinant. The one-row result here uses correlated changes of old stage coefficients and weights with congruences whose moduli can be extremely large. It gives no practical bound on the common mantissa length, number of digits needed for a given tolerance, or arithmetic quality of the result. Its scope is order three, not higher-order or general sparsity-preserving repairs.

## Exact replay

The standalone wrapper reuses the pinned exact rational helper prefix in the neighboring `same-support-order3-radix/verify.js`. Run `sha256sum -c INPUTS.sha256 && node verify.js > actual.json && cmp actual.json expected.json` from this directory. In the replay, a residue class `r mod M` is approximated on a common `B^(-k)` grid by selecting the integer numerator congruent to `r B^k mod M` next to the desired real numerator; choose `k` so the exact mesh bound meets the tolerance. The degenerate quadratic branches use integer square-root brackets. The Bezout correction chooses its free parameter on another dense radix grid. All decisions and all four paid order equations are checked using exact integers and rationals. Forty repairs test ten nominal tableaux/clock choices in bases six, twelve and thirty, including 12 zero/repeated-clock quadratic branches, four vanishing-`K` perturbations, 20 nonunit-`K` congruences, six families with the nominal unit clock retained (24 repairs), old-zero activation guards and all nonzero signs. The maximal observed denominator length is 278 binary bits. Tests with a deliberately perturbed predecessor clock include its distance in their finite-sample error bound; the separate density argument proves arbitrarily close unit choices. These are exact finite examples, not a uniform mantissa-size estimate.
