# A seven-stage near-order-seven family with two-thirds coefficient-cap exponent

For an ordinary seven-stage explicit RK tableau define
$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le7}|t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1|.
$$

**Theorem.** There is a rational one-parameter family of seven-stage explicit tableaux, with rational $h>0$ tending to zero, satisfying
$$
              \boxed{\delta=\frac{1919473}{11250}h^2+O(h^3),
              \qquad M=\frac{13}{15h^3}+O(h^{-2}).}
 \tag{1}
$$
The unrestricted seven-stage residual under coefficient cap $M\le R$ can therefore decay as $O(R^{-2/3})$. This improves the [half-power construction](../erk-near-order-seven-half-power), with optimal exponent now in $[2/3,1]$ by the [universal linear obstruction](../erk-near-order-general-linear). This is not a tableau of exact order seven. The lower-order conditions are also allowed small residuals, necessarily so for order six by the [positive exact-six gap](../erk-near-order-seven-exact-six-explicit-gap).

The construction uses two groups of three clocks, at zero and one, and a singleton interior clock. Their two successive separation scales are deliberately different, and a first-order perturbation of the limiting rational matrix makes every order residual vanish to first order.

## 1. Explicit formulas

Use the clock vector
$$
 \mathbf c(h)\coloneqq
     (0,h^2,h,1/3,1+h,1,1+h^2)^{\mathsf T}.
 \tag{2}
$$
In each group of three clocks, take the Newton interpolation basis with these ordered nodes. Thus the map from Newton coefficients to stage values is the lower-triangular matrix
$$
 T(h)\coloneqq
 \begin{pmatrix}
 1&0&0&0&0&0&0\\
 1&h^2&0&0&0&0&0\\
 1&h&h^2(1-h)&0&0&0&0\\
 0&0&0&1&0&0&0\\
 0&0&0&0&1&0&0\\
 0&0&0&0&1&-h&0\\
 0&0&0&0&1&-h+h^2&-h^3(1-h)
 \end{pmatrix}.
 \tag{3}
$$
The last block uses coordinates relative to the first clock $1+h$ of the final group.

Define the following rational matrices:
$$
 A_0\coloneqq
 \begin{pmatrix}
 0&0&0&0&0&0&0\\
 1&0&0&0&0&0&0\\
 0&1/2&0&0&0&0&0\\
 1/3&1/18&1/81&0&0&0&0\\
 -49/5&-31/10&-13/15&54/5&0&0&0\\
 -1704/25&-543/25&-156/25&3483/50&-1/2&0&0\\
 -2994/125&-1173/125&-441/125&9801/500&87/20&-1&0
 \end{pmatrix},
 \tag{4}
$$
$$
 A_1\coloneqq
 \begin{pmatrix}
 0&0&0&0&0&0&0\\
 0&0&0&0&0&0&0\\
 0&0&0&0&0&0&0\\
 0&0&-2/243&0&0&0&0\\
 -1478/25&-476/25&-416/75&1503/25&0&0&0\\
 -8097/125&-5873/250&-3089/375&30213/500&87/20&0&0\\
 -298921/625&-95407/625&-172469/3750&2474793/5000&-3337/200&0&0
 \end{pmatrix}.
 \tag{5}
$$
The corresponding rational weight rows are
$$
 \begin{aligned}
 \mathbf b_0^{\mathsf T}&\coloneqq
 (-1/70,-1/35,-1/210,729/1120,407/1120,-29/560,1/168),\\
 \mathbf b_1^{\mathsf T}&\coloneqq
 (-319/420,-83/420,-17/420,2187/2240,-1457/6720,-461/1680,19/840).
 \end{aligned}
 \tag{6}
$$
For $0<h<1/3$, define the ordinary tableau
$$
 \begin{gathered}
 \widehat A(h)\coloneqq A_0+hA_1,\qquad
 \widehat{\mathbf b}(h)^{\mathsf T}\coloneqq
                 \mathbf b_0^{\mathsf T}+h\mathbf b_1^{\mathsf T},\\
 A(h)\coloneqq T(h)\widehat A(h)T(h)^{-1},\qquad
 \mathbf b(h)^{\mathsf T}\coloneqq
                \widehat{\mathbf b}(h)^{\mathsf T}T(h)^{-1}.
 \end{gathered}
 \tag{7}
$$
The matrices $T(h)$ and $T(h)^{-1}$ are lower triangular, while $\widehat A(h)$ is strictly lower triangular. Hence $A(h)$ is strictly lower triangular. Its row sums are exactly (2), and every coefficient is rational when $h$ is rational.

## 2. Why the residual is second order in the separation parameter

As in the half-power construction, transport the componentwise product through $T(h)$. For rational $h$ the resulting algebra is the direct product
$$
 \mathcal A_h\coloneqq
 \mathbb Q[X]/(X(X-h^2)(X-h))
 \ \times\ \mathbb Q\ \times\
 \mathbb Q[Y]/(Y(Y+h)(Y+h-h^2)).
$$
It is expressed in the Newton bases from (3), and its unit is $(1,0,0,1,1,0,0)^{\mathsf T}$. The structure constants of multiplication are polynomial in $h$: multiply polynomials, reduce modulo the monic defining relations, then express the remainders in the monic Newton basis.

At $h=0$ the algebra becomes $\mathbb Q[X]/X^3\times\mathbb Q\times\mathbb Q[Y]/Y^3$. Using (4) and the first row of (6) on this limiting algebra, all 85 rooted-tree elementary weights through order seven are exactly $1/t!$.

We obtained (4) by prescribing the clock vector in the limiting algebra, imposing $A_0\mathbf c=\mathbf c^2/2$, and solving the linear moments of the remaining entries. We then differentiated the 85 order conditions in the transported algebra, allowing its clocks, matrix entries, and weights to vary. The perturbation (5) and second row of (6) solves the resulting homogeneous first-order equations for the clock variation $(0,0,1,0,1,0,0)^{\mathsf T}$. In particular the first-order movements of clocks three and five are permitted even though the final two clocks must remain at one to first order. The remaining clock separations in (2) enter at second order.

For completeness, no assertion about the full solution space of those linear equations is needed here. The companion exact replay simply checks the displayed matrices and weights: for all 85 trees, the factorial-cleared residual in $\mathcal A_h$ is a polynomial in $h$, whose constant and linear coefficients are zero. The largest absolute quadratic coefficient within each grade is:

| Grade | Maximum absolute quadratic coefficient |
|---:|---:|
| 1 | 0 |
| 2 | $1457/3360$ |
| 3 | $22801/5600$ |
| 4 | $523993/30000$ |
| 5 | $36173197/630000$ |
| 6 | $653731/5250$ |
| 7 | $1919473/11250$ |

For $h\ne0$ the transported product gives exactly the ordinary weight vectors of the physical tableau (7). Taking the maximum of a finite set of polynomials, with the largest nonzero quadratic coefficient above, proves the stated residual in (1).

## 3. The coefficient scale

The head and tail blocks of $T(h)^{-1}$ both have at most third-order poles at zero. The exact Laurent leading coefficients of (7) are
$$
 \lim_{h\to0^+}h^3 A(h)=
 \begin{pmatrix}
 0&0&0&0&0&0&0\\
 0&0&0&0&0&0&0\\
 0&0&0&0&0&0&0\\
 1/81&-1/81&0&0&0&0&0\\
 -13/15&13/15&0&0&0&0&0\\
 -13/15&13/15&0&0&0&0&0\\
 -13/15&13/15&0&0&0&0&0
 \end{pmatrix}
$$
and
$$
 \lim_{h\to0^+}h^3\mathbf b(h)^{\mathsf T}
       =(-1/210,1/210,0,0,0,1/168,-1/168).
$$
The remainder in each coefficient is $O(h^{-2})$. Hence the maximum absolute coefficient is exactly at the scale in (1).

For a sufficiently large cap $R$, choose $h$ proportional to $R^{-1/3}$ with a constant slightly larger than $(13/15)^{1/3}$. Equations (1) ensure $M\le R$ eventually and $\delta=O(R^{-2/3})$. Rational approximations of these parameters preserve the asymptotic inequalities.

## 4. Exact replay

Run `python -B verify.py` with SymPy. The script checks the transported multiplication symbolically, all 85 elementary weights through the quadratic residual coefficient, the two Laurent limits, and the corresponding ordinary explicit-stage weights at several strictly positive rational parameters. It neither uses floating-point order tolerances nor relies on the exploratory Jacobian search. These results are written mathematical arguments with exact algebraic replay, not yet Lean-native certificates. They do not change the ordinary exact-order stage limits or give a practical numerical-quality recommendation.
