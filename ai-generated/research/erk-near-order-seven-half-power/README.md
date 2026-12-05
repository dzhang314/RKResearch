# A seven-stage near-order-seven family with square-root coefficient-cap decay

For an explicit real seven-stage RK tableau define
$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le7}|t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1|.
$$

**Theorem.** There is a rational one-parameter family of seven-stage explicit tableaux, with a positive rational parameter $\varepsilon\to0$, such that
$$
               \boxed{\delta=4\varepsilon+O(\varepsilon^2),
               \qquad M=\frac{13}{12\varepsilon^2}+O(\varepsilon^{-1}).}
 \tag{1}
$$
In particular the unrestricted seven-stage order-seven target is attainable in the limit with residual $O(M^{-1/2})$. This improves the [previous uniform Euler-head construction](../erk-near-order-uniform-euler-head), whose decay exponent at seven stages was $1/3$. The [universal linear obstruction](../erk-near-order-general-linear) bounds the optimal exponent by one. Thus the unrestricted seven-stage exponent is currently in $[1/2,1]$.

Every tableau in this family is an ordinary explicit RK method for nonzero $\varepsilon$. Their order-seven residual tends to zero, but the lower-order residuals need not vanish exactly. This qualification is essential: the [positive exact-six gap](../erk-near-order-seven-exact-six-explicit-gap) excludes convergence to order seven while exact order six is retained.

## 1. A fixed tableau in a varying algebra

The construction uses two groups of clocks which coalesce: the first three tend to zero and the last two tend to one. To calculate the elementary weights without subtracting divergent coefficients, use a Newton interpolation basis on each group.

Let
$$
 T_\varepsilon\coloneqq
 \begin{pmatrix}
 1&0&0&0&0&0&0\\
 1&\varepsilon&0&0&0&0&0\\
 1&2\varepsilon&2\varepsilon^2&0&0&0&0\\
 0&0&0&1&0&0&0\\
 0&0&0&0&1&0&0\\
 0&0&0&0&0&1&0\\
 0&0&0&0&0&1&\varepsilon
 \end{pmatrix}.
 \tag{2}
$$
Its first block maps coefficients of a quadratic polynomial in the Newton basis $1,t,t(t-\varepsilon)$ to its values at $0,\varepsilon,2\varepsilon$. Its last block does the same for a linear polynomial at offsets $0,\varepsilon$. The two singleton coordinates are unchanged.

Use the following fixed rational matrix and weight row in these coordinates:
$$
 \widehat A\coloneqq
 \begin{pmatrix}
 0&0&0&0&0&0&0\\
 1&0&0&0&0&0&0\\
 0&1/2&0&0&0&0&0\\
 1/3&1/18&1/81&0&0&0&0\\
 -14/15&-14/45&-32/405&8/5&0&0&0\\
 259/16&37/8&13/12&-18&45/16&0&0\\
 9325/32&1343/16&157/8&-333&1395/32&-1&0
 \end{pmatrix},
 \tag{3}
$$
$$
 \widehat{\mathbf b}^{\mathsf T}\coloneqq
 (219/1120,\ 9/560,\ 1/840,\ 81/280,\ 81/224,\ 43/280,\ -1/140).
 \tag{4}
$$
For $\varepsilon>0$, define the ordinary tableau
$$
 A_\varepsilon\coloneqq T_\varepsilon\widehat A T_\varepsilon^{-1},
 \qquad
 \mathbf b_\varepsilon^{\mathsf T}\coloneqq
           \widehat{\mathbf b}^{\mathsf T}T_\varepsilon^{-1}.
 \tag{5}
$$
Since $T_\varepsilon$ is invertible and lower triangular, $A_\varepsilon$ is strictly lower triangular. The vector of physical clocks is exactly
$$
 A_\varepsilon\mathbf1=(0,\varepsilon,2\varepsilon,1/3,2/3,1,1+\varepsilon)^{\mathsf T}.
$$
The tableau is rational for rational $\varepsilon$.

## 2. The order-seven limiting algebra

To verify (1), transport componentwise multiplication through (2). In Newton coordinates, for $\varepsilon>0$, this is equivalently multiplication in the direct product
$$
 \mathcal A_\varepsilon\coloneqq
 \mathbb Q[t]/(t(t-\varepsilon)(t-2\varepsilon))
 \ \times\ \mathbb Q\ \times\ \mathbb Q
 \ \times\ \mathbb Q[s]/(s(s-\varepsilon)),
 \tag{6}
$$
with the displayed Newton bases in the first and last factors. Its unit is $(1,0,0,1,1,1,0)^{\mathsf T}$. The multiplication rule is polynomial in $\varepsilon$: multiply polynomials, reduce by the indicated monic polynomials, and express the remainders in the Newton bases.

The limiting algebra at $\varepsilon=0$ is
$$
          \mathbb Q[t]/(t^3)\times\mathbb Q\times\mathbb Q
                         \times\mathbb Q[s]/(s^2),
$$
using the same seven coordinates, now the Taylor coefficient coordinates of the first and last factors. The transported matrix $\widehat A$ is fixed. Define limiting tree vectors recursively by assigning the unit to $\bullet$, applying $\widehat A$ for extension and using the product of the algebra for rooted sum. This is an algebraic limiting object rather than an ordinary RK tableau at $\varepsilon=0$.

For every rooted tree $t$ of order at most seven, evaluating these vectors against the fixed row (4) gives exactly $1/t!$. The companion exact calculation checks each of the 85 rooted trees individually over $\mathbb Q$. This is a finite algebraic verification of all elementary weights, not a numerical fit.

One way to obtain (3)–(4) is to prescribe the limiting clock vector and the second-stage-order identity $\widehat A\widehat{\mathbf c}=\widehat{\mathbf c}^{,2}/2$ in this algebra. The seven pure-power moments then determine (4) by Hermite quadrature, while the ten entries of $\widehat A$ left free by the clock and stage-order equations are determined by the ten linear evaluations
$$
 \widehat{\mathbf b}^{\mathsf T}
    \bigl(\widehat{\mathbf c}^{,j}
          (\widehat A\widehat{\mathbf c}^{,m})\bigr)
       =\frac1{(m+1)(m+j+2)}\qquad(2\le m\le5,\ 0\le j\le5-m).
$$
The other rooted-tree identities also hold on the resulting fixed matrix, as the full exact replay confirms. No completeness of this reconstruction is needed.

Because the transported multiplication rule is polynomial in $\varepsilon$ and (3)–(4) are fixed, each factorial-cleared residual of (5) is a polynomial in $\varepsilon$, with constant term zero. The maximum absolute coefficient of its linear term within each grade is:
 
| Grade | Maximum absolute linear coefficient |
|---:|---:|
| 1 | 0 |
| 2 | 0 |
| 3 | $3/112$ |
| 4 | $5/28$ |
| 5 | $23/56$ |
| 6 | $117/112$ |
| 7 | $4$ |

All entries in the table are exactly verified in the replay by the first-order formal arithmetic. Since the set of trees is finite, this proves $\delta=4\varepsilon+O(\varepsilon^2)$, including the lower bound from the nonzero grade-seven coefficient.

## 3. The coefficient cap

By (2), each entry of $T_\varepsilon$ is bounded and each entry of its inverse is $O(\varepsilon^{-2})$. Hence all physical coefficients in (5) are $O(\varepsilon^{-2})$. More precisely, straightforward rational expansion gives
$$
 \lim_{\varepsilon\to0^+}\varepsilon^2 A_\varepsilon
 =\begin{pmatrix}
 0&0&0&0&0&0&0\\
 0&0&0&0&0&0&0\\
 0&0&0&0&0&0&0\\
 1/162&-1/81&1/162&0&0&0&0\\
 -16/405&32/405&-16/405&0&0&0&0\\
 13/24&-13/12&13/24&0&0&0&0\\
 13/24&-13/12&13/24&0&0&0&0
 \end{pmatrix}
$$
and
$$
 \lim_{\varepsilon\to0^+}\varepsilon^2\mathbf b_\varepsilon^{\mathsf T}
      =(1/1680,-1/840,1/1680,0,0,0,0).
$$
Consequently the largest absolute coefficient has leading scale $13/(12\varepsilon^2)$, with remainder $O(\varepsilon^{-1})$. This completes (1). In particular $\delta^2M\to52/3$.

For a sufficiently large cap $R$, take $\varepsilon$ proportional to $R^{-1/2}$ with a constant slightly larger than $\sqrt{13/12}$. Then $M\le R$ eventually and $\delta=O(R^{-1/2})$. Rational parameters can approach these choices without affecting the estimate.

## 4. Verification and scope

Run `python -B verify.py` for an independent exact-rational calculation of all 85 limiting tree weights, first-order residuals, the Laurent coefficients of (5), and ordinary-tableau checks at several rational parameters. The code verifies the transported polynomial product from (2) as well as the raw-tableau recursion. The limiting algebra proof is purely algebraic; it is not yet a Lean-native certificate. There is no change in the ordinary exact-order stage minimum, and no claim of practical integration or roundoff quality for these highly ill-conditioned coefficients.
