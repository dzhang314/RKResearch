# A polynomial, rather than exponential, coefficient-growth exponent for approximate order

**Main result.** For every integer $p\ge5$, there are rational $p$-stage explicit RK tableaux with
$$
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^\mathsf T\!\boldsymbol\Phi_t(A)-1|
   =\Theta_p(\varepsilon),\qquad
 M\coloneqq\max(1,\max_{i,j}|a_{ij}|,\max_i|b_i|)
   =\Theta_p(\varepsilon^{-(p-4)}).\tag{1}
$$
Here $\varepsilon>0$ tends to zero through rational values. The earlier [three-fixed-stage construction](../erk-near-order-three-fixed-stages) used the exponent $2^{p-4}-1$. Formula (1) is a constructive bound; it is not an assertion of the globally optimal exponent. Together with the existing quantitative lower obstruction and semialgebraic power-law characterization, it gives a lower bound $1/(p-4)$ for the optimal decay exponent of $\delta$ as a function of $M$ for all $p\ge5$. A separate five-stage construction improves that special case further.

An additional result compares two different conditioning notions on these same tableaux. The true worst first-order relative coefficient perturbation of the order residuals grows as $\Theta(\varepsilon^{-(p-4)})$, whereas the corresponding unsigned tree monomial mass grows as $\Theta(\varepsilon^{-(p-1)(p-4)})$. In this cancellation regime, treating all monomials as independent errors can drastically overstate the actual relative coefficient sensitivity.

## 1. The construction

The goal is to replace the superincreasing clustering powers by equally spaced nodes. Set
$$
 r\coloneqq p-3,\qquad
 v\coloneqq\frac{r+1}{r+3},\qquad u\coloneqq\frac{r+1}{r+2}v,
 \qquad
 \mathbf c\coloneqq(0,\varepsilon,2\varepsilon,\ldots,(r-1)\varepsilon,u,v,1)^\mathsf T.
 \tag{2}
$$
Use ordinary consecutive forward Euler steps of length $\varepsilon$ at the first $r$ nodes: $a_{ij}=\varepsilon$ for $1\le j<i\le r$. At each of the final three stages integrate the Lagrange interpolant of all earlier derivative samples up to the new node. Integrate the interpolant through all $p$ samples from zero to one for the output weights. All coefficients are rational when $\varepsilon$ is rational and small enough that the nodes are distinct.

The important distinction from the preceding construction is that *only* the tail stages and output use interpolation; the initial stages are Euler steps, not interpolatory integrators.

## 2. The head has an exact polynomial structure

Let $t$ be any rooted tree with $n$ vertices, and let $m=0,\ldots,r-1$ denote an Euler sample index. There is a polynomial $P_t$ of degree $n-1$ with leading coefficient $n/t!$ such that the corresponding Butcher weight vector on the Euler stages is
$$
 (\boldsymbol\Phi_t(A))_{m+1}=\varepsilon^{n-1}P_t(m).
 \tag{3}
$$

For the one-vertex tree this is immediate. For an arbitrary tree, a child $s$ of order $k$ contributes at the root the factor
$$
 \varepsilon^k\sum_{j=0}^{m-1}P_s(j).
$$
Discrete summation of a degree-$(k-1)$ polynomial is a degree-$k$ polynomial whose leading coefficient is divided by $k$; this follows, for example, by summing the falling factorial basis. Thus this factor's polynomial in $m$ has leading coefficient $1/s!$. Multiplication over the children and the tree-factorial recursion give (3).

Consequently the degree-$(r-1)$ initial interpolating polynomial converges coefficientwise to the Taylor polynomial through degree $r-1$ of the exact tree test-equation derivative $nx^{n-1}/t!$:

- If $n\le r$, the interpolant is exactly $\varepsilon^{n-1}P_t(x/\varepsilon)$; its leading coefficient is exact and every lower coefficient is $O(\varepsilon)$.
- If $n>r$, it is $\varepsilon^{n-1}$ times a fixed polynomial in $x/\varepsilon$ of degree at most $r-1$. Every coefficient is $O(\varepsilon^{n-r})=O(\varepsilon)$; the target Taylor polynomial is zero.

This is the key improvement: no hierarchy of differently shrinking head clocks is needed. The same argument by itself gives a particularly simple, all-clustered $p$-stage construction with coefficient growth $O(\varepsilon^{-(p-1)})$: use $p$ consecutive tiny Euler steps and integrate their derivative interpolant.

## 3. Complete the method with the same three-node limit

At each appended node, Newton's interpolation formula adds the previous nodal product times one divided difference. Its denominator converges to a nonzero number, because the new node is distinct from zero and from the preceding tail nodes. Evaluation, products over child states and integration therefore preserve coefficientwise $O(\varepsilon)$ convergence, for each fixed rooted tree.

The limiting Hermite scheme is exactly that of the [three-fixed-stage proof](../erk-near-order-three-fixed-stages): exact Taylor coefficients of the derivative at zero through degree $r-1$, then samples at $u,v,1$. Its output weight at $u$ is zero; the other two weights $\beta_v,\beta_1$, and the stage coefficients multiplying the sample at $u$, obey
$$
 \beta_v v^r=\frac{r+3}{2(r+1)(r+2)},\qquad
 \beta_1=\frac1{2(r+2)},\qquad
 a_{v,u}=\frac{v^{r+1}}{(r+1)u^r},\qquad
 a_{1,u}=-\frac1{(r+1)u^r}.
 \tag{4}
$$
The two elementary identities are $\int_0^v x^r(x-u)\,dx=0$ and $\beta_v a_{v,u}+\beta_1 a_{1,u}=0$. They imply that the Hermite scheme matches every elementary weight through grade $r+3=p$, as proved in the preceding packet. Since our new head converges to the same initial polynomial, every order residual through $p$ is $O(\varepsilon)$.

In fact the error cannot be of higher order on this family. For head Euler stages,
$$
 (2A\mathbf c-\mathbf c^{\odot2})_i=-\varepsilon c_i\quad(i\le r);
$$
the three tail values are zero because their rules integrate linear polynomials exactly. The output also integrates every polynomial through degree $p-1$, so
$$
 6\mathbf b^\mathsf T\! A\mathbf c-1
   =-3\varepsilon\sum_{i=1}^r b_i c_i.
 \tag{5}
$$
Using the exact output first moment and the limiting tail weights from (4), the sum at the right tends to
$$
 \frac12-\beta_v v-\beta_1
   =\frac{(r+1)-((r+3)/(r+1))^r}{2(r+2)}>0.
 \tag{6}
$$
For $r=2,\ldots,6$ the last inequality is a finite rational check, and for $r\ge7$ it follows from $((r+3)/(r+1))^r<e^2<8\le r+1$. This proves $\delta=\Theta(\varepsilon)$. The family has exact order two, not exact ordinary order $p$.

## 4. Coefficient growth

Write $L\coloneqq r-1=p-4$. Every cluster interpolation denominator has $L$ differences of size $\varepsilon$, with all other differences tending to nonzero constants. Thus the head-to-tail and head-to-output coefficients are $O(\varepsilon^{-L})$; all tail-to-tail and tail output coefficients remain bounded. The head stage entries are just $\varepsilon$.

The exact coefficient residues of the head output weights are
$$
 \varepsilon^L b_j\longrightarrow \frac{(-1)^{r-j}}{(j-1)!(r-j)!}
 \frac{2}{r(r+1)^2(r+2)}\qquad(1\le j\le r).
 \tag{7}
$$
Indeed the tail factors in the Lagrange numerator and denominator contribute
$$
 \int_0^1 x^{r-1}(1-x/u)(1-x/v)(1-x)\,dx
 =\frac{2}{r(r+1)^2(r+2)}.
$$
Every residue in (7) is nonzero. Hence $M=\Theta(\varepsilon^{-L})$, and
$$
 \varepsilon^L\sum_i|b_i|\ \longrightarrow \frac{2^r}{(r-1)!r(r+1)^2(r+2)}.
 \tag{8}
$$

For example, at $p=12$ and $\varepsilon=10^{-30}$, exact rational arithmetic gives a maximum normalized order residual $3.896\times10^{-29}$, with largest coefficient $1.586\times10^{235}$. This is still completely impractical, but much smaller than the exponential-exponent construction. It is an asymptotic approximation theorem, not a method recommendation or a change in any exact stage-count bound.

## 5. Relative coefficient sensitivity versus unsigned monomials

Consider independent relative perturbations to all raw tableau entries, preserving zeros and explicitness. For an uncertainty parameter $\eta>0$, replace every entry $a_{ij}$ and $b_i$ by itself times $1+\Delta$, with an independent $|\Delta|\le\eta$. This is a deterministic coefficient uncertainty model, not a floating-point implementation model.

Define the maximum relative Jacobian row sum of the normalized order residuals and the unsigned monomial mass by
$$
 \begin{split}
 S_p&\coloneqq
  \max_{|t|\le p}t!\left(\sum_{i>j}\left|a_{ij}\frac{\partial}{\partial a_{ij}}
 (\mathbf b^\mathsf T\boldsymbol\Phi_t(A))\right|+
 \sum_i\left|b_i\frac{\partial}{\partial b_i}(\mathbf b^\mathsf T\boldsymbol\Phi_t(A))\right|\right),\\
 U_p&\coloneqq\max_{|t|\le p}t!\,|\mathbf b|^\mathsf T\boldsymbol\Phi_t(|A|).
 \end{split}
 \tag{9}
$$
The second quantity is a rigorous absolute bound on the sum of monomial magnitudes; replacing every occurrence of a coefficient by its worst perturbation gives elementary perturbation bound $((1+\eta)^{|t|}-1)\,t!|\mathbf b|^\mathsf T\boldsymbol\Phi_t(|A|)$. There are only $|t|$ coefficient occurrences in each rooted-tree monomial.

We show on this family
$$
 S_p=\Theta(\varepsilon^{-L}),\qquad U_p=\Theta(\varepsilon^{-(p-1)L}).
 \tag{10}
$$
For the first upper bound, a stronger finite-perturbation statement holds: if $\eta\varepsilon^{-L}\le1$, every normalized elementary weight changes by $O(\eta\varepsilon^{-L})$. On the Euler head, each grade-$n$ weight vector changes by $O(\eta\varepsilon^{n-1})$, since its coefficient polynomial is homogeneous of degree $n-1$ in entries that are all $O(\varepsilon)$. The unperturbed tail weight vectors are bounded by the limiting-scheme argument. In each tail row, multiplication by the perturbed head-to-tail block changes the contribution by $O(\eta\varepsilon^{-L})$. All later row coefficients on earlier tail samples are bounded. Inducting on the three tail stages, addition and multiplication of the finitely many bounded tree quantities preserves $O(\eta\varepsilon^{-L})$; the assumption ensures that the perturbed quantities remain bounded. The output head weights and tail weights have the same respective bounds, so the result applies to the output elementary weights. Taking the derivative with respect to $\eta$ at zero yields the upper bound for $S_p$.

The consistency (one-vertex) residual alone has exact worst-case relative output perturbation $\eta\sum_i|b_i|$. Equation (8) proves the matching lower bound for $S_p$.

For $U_p$, the absolute row sums of $A$ are $O(\varepsilon^{-L})$, forcing every grade-$n$ absolute tail vector to be $O(\varepsilon^{-(n-1)L})$. The tail output weights are bounded, and the absolute head stage vectors are still $O(\varepsilon^{n-1})$; multiplying by the head output weights gives at worst $O(\varepsilon^{n-1-L})$. This proves the upper bound for $U_p$. For the lower bound, the absolute row sum of the stage at $v$ is $\Theta(\varepsilon^{-L})$: the leading numerator integral on its cluster terms is nonzero since
$$
 \int_0^v x^{r-1}(1-x/u)\,dx
 =\frac{v^r}{r(r+1)^2}.
$$
Its output weight tends to the nonzero $\beta_v$ in (4). The $p$-vertex bush therefore already contributes $\Theta(\varepsilon^{-(p-1)L})$.

It follows directly that optimizing the **actual worst possible** order residual over this family, with independent coefficient uncertainty $\eta$, gives
$$
 \inf_{\varepsilon}
 \sup_{|\Delta|\le\eta}
 \delta(A_\varepsilon\odot(1+\Delta_A),\mathbf b_\varepsilon\odot(1+\Delta_b))
 \;=\;\Theta_p(\eta^{1/(p-3)}),\qquad \eta\downarrow0 .
 \tag{11}
$$
Restrict the infimum to any sufficiently small fixed positive parameter interval. The lower bound is the maximum of the unperturbed residual $\Theta(\varepsilon)$ and the exact consistency perturbation $\Theta(\eta\varepsilon^{-L})$; the upper follows by choosing $\varepsilon\asymp\eta^{1/(L+1)}$ and the finite-perturbation theorem. In contrast using only the unsigned monomial bound predicts the far weaker exponent $1/((p-1)L+1)$ on this family.

Neither (10) nor (11) claims that actual nearest-even rounding, or time stepping on any particular ODE, has this worst-case behavior. Relative Jacobian sensitivity and unsigned monomial mass measure two different things; exact cancellation correlations are central to the difference.

## 6. Exact replay

The shared rooted-tree enumeration is imported from the [all-orders construction](../erk-near-order-p-stage-closure); the three-tail proof is not duplicated. Requires Python, gmpy2 and SymPy.

    OPENBLAS_NUM_THREADS=1 python -B uniform_head.py --jobs 2

This executes 46,500 exact rational tree checks on 26 tableaux (orders 5--12), 2,475 additional exact relative Jacobian and unsigned monomial checks (orders 5--9), and exact finite relative perturbation controls. The ordered grade residuals and sensitivity values have binary exact hashes in the compact receipt. Symbolic checks verify the integral constants and falling-factorial identity. The asymptotic assertions above follow from the proof for arbitrary p, not from regression of numerical slopes. These are not Lean certificates.
