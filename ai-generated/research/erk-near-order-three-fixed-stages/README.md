# Three final stages can stay separated in the approximate order-p construction

The [all-orders approximation theorem](../erk-near-order-p-stage-closure) showed that $p$ explicit stages can make all rooted-tree order conditions through $p$ arbitrarily accurate, despite the exact order barrier beginning at $p=5$. Its construction used very large coefficients. The question here is **how large they need to get**, not whether an exact solution has appeared.

**Improvement.** For $p\ge5$, a rational family of $p$-stage tableaux satisfies normalized order residual $O(\varepsilon)$ with largest absolute coefficient $O_p(\varepsilon^{-(2^{p-4}-1)})$. The previous construction used exponent $2^{p-1}-1$. At five stages the exponent drops from **15 to 1**. More precisely, in our five-stage family,
$$
 \max_{1\le|\tau|\le5}|\tau!\,\mathbf b^\top\boldsymbol\Phi_\tau(A)-1|
   = \tfrac4{11}\varepsilon+O(\varepsilon^2),\qquad
 \max_{i,j}(|a_{ij}|,|b_i|)=\tfrac7{54}\varepsilon^{-1}+O(1).\tag{1}
$$
The product tends to $14/297$. This is a **constructive upper bound** on the size needed to reach small residual. It is not a universal lower bound for all five-stage tableaux. At any small nonzero parameter the exact order-three chain condition still fails.

## Construction and order proof

Use the same stage rule throughout: stage $i$ integrates, up to the new node $c_i$, the Lagrange interpolant of the derivatives already evaluated at $c_1,\ldots,c_{i-1}$; the output integrates the interpolant at all stages from zero to one. With $r=p-3$ use only the first $r$ nodes to approximate derivatives at zero:
$$
 c_1\coloneqq0,\qquad c_i\coloneqq\varepsilon^{2^{r-i}}\quad(2\le i\le r),
 \qquad(c_{r+1},c_{r+2},c_{r+3})\coloneqq(u,v,1),\qquad
 v\coloneqq\frac{r+1}{r+3},\quad u\coloneqq\frac{r+1}{r+2}v.\tag{2}
$$
For small positive $\varepsilon$ the nodes are strictly increasing. This also works for $p=4$ with no coalescing nodes; it gives an ordinary order-four method. In the case $p=5$ the nodes are simply $0,\varepsilon,9/20,3/5,1$.

**First goal: identify the limiting method.** Use the rooted-tree test $y'_\sigma(x)=q x^{q-1}/\sigma!$, $y_\sigma(x)=x^q/\sigma!$, $q=|\sigma|$, from the [preceding proof](../erk-near-order-p-stage-closure). A root's numerical derivative is the product of the numerical child states, and its final output is its elementary weight.

After the $r$ clustered nodes, their computed interpolating polynomial converges with error $O(\varepsilon)$ to the Taylor polynomial of the exact test derivative at zero of degree $r-1$. To see this, the stage derivative errors are $O(c_i^i)$ by the preceding proof. The bound on each Lagrange cardinal polynomial on $[0,1]$ there is $O((c_i^{i-1}\prod_{j=i+1}^r c_j)^{-1})$ for $i\ge2$. Each input error therefore contributes $O(\varepsilon)$ uniformly. The first stage is exact. With exact data the interpolation is exact when $q\le r$. If $q>r$, the derivative vanishes at zero and every sampled value is $O(c_i^r)$, so the interpolant is uniformly $O(\varepsilon)$ as well. Uniform convergence in this fixed, finite-dimensional polynomial space implies coefficientwise convergence.

At each subsequent node, the usual Newton interpolation correction is a multiple of the previous nodal product $\prod(x-c_i)$. Its denominator is that product evaluated at the new node; this is bounded away from zero after the clustered factors converge to $x^r$. Thus adding $u,v,1$, evaluating stages, and integrating all preserve the $O(\varepsilon)$ approximation. It suffices to check the **limiting Hermite scheme**, which starts with the exact first $r$ Taylor coefficients of the derivative at zero and appends three ordinary derivative samples. For $r=1$ the initial polynomial is simply the derivative at zero.

**Second goal: cancel precisely the internal errors that reach the output through grade $p$.** In the limiting scheme the output quadrature integrates through polynomial degree $r+2$. Let $\beta_u,\beta_v,\beta_1$ be its weights at the three ordinary nodes. Direct integration gives
$$
 \beta_u=0,\qquad \beta_v v^r=\frac{r+3}{2(r+1)(r+2)},\qquad
 \beta_1=\frac{1}{2(r+2)}.\tag{3}
$$
The first identity follows from $\int_0^1 x^r(x-v)(x-1)\,dx=0$; the other two follow from the moments of $x^r,x^{r+1}$. The coefficients multiplying the sample at $u$ in the stages at $v$ and 1 are
$$
 a_{v,u}=\frac{v^{r+1}}{(r+1)u^r},\qquad
 a_{1,u}=\frac{1/(r+2)-v/(r+1)}{u^r(u-v)}=-\frac1{(r+1)u^r}.
 \tag{4}
$$
The two identities needed for the stage errors are consequently
$$
 \int_0^v x^r(x-u)\,dx=0,\qquad \beta_v a_{v,u}+\beta_1 a_{1,u}=0.\tag{5}
$$

At $u$, the initial Taylor integral gives the correct state on every tree through grade $r$, hence the correct derivative on every tree through grade $r+1$.

At $v$, the Hermite rule based on the initial data and the sample at $u$ integrates all degrees through $r$. By the first identity in (5), it also integrates degree $r+1$: its only possible monic interpolation remainder in that degree is $x^r(x-u)$. Therefore the states through grade $r+1$ are exact. For a tree $\sigma$ of grade $r+2$, the state error at $v$ is exactly $a_{v,u}$ times the derivative error at $u$ on $\sigma$.

At the stage 1 the available rule already integrates degrees through $r+1$. The derivative at $v$ is exact through grade $r+2$ by the preceding paragraph. Thus its states through grade $r+1$ are exact, and the state error for a tree $\sigma$ of grade $r+2$ is exactly $a_{1,u}$ times the same derivative error at $u$.

It follows that the derivatives at $v$ and 1 are exact through grade $r+2$. At grade $r+3=p$ the only possible error is on an extension $[\sigma]$ of a tree of grade $r+2$; on every other tree all children have grade at most $r+1$. For this extension the two derivative errors at $v$ and 1 equal the state errors on $\sigma$ just computed. Their weighted sum is zero by the second identity in (5). The sample at $u$ has output weight zero. Since the output integrand of a grade-$p$ tree is a polynomial of degree $p-1=r+2$, exact quadrature now proves the ordinary order conditions. This argument concerns the **limiting data**, not an exact finite-$\varepsilon$ method. ∎

## Coefficient growth and sharpness on this curve

Write $L=2^{r-1}-1$. The entire tableau has entrywise magnitude $O(\varepsilon^{-L})$. For a clustered node with index $i\ge2$ the inverse nodal denominator grows at most as $\varepsilon^{-(i2^{r-i}-1)}$, with $i2^{r-i}-1\le L$. The first node has exponent $L$ as well; the factors involving $u,v,1$ remain bounded when divided by their mutual differences. The numerator integrals have bounded limits.

The first weight gives a matching lower asymptotic for this family:
$$
 b_1\sim(-1)^{r-1}\frac{2}{r(r+1)^2(r+2)}\,\varepsilon^{-L}.\tag{6}
$$
After the clustered factors at zero are removed, the remaining integral is $\int_0^1 x^{r-1}(1-x/u)(1-x/v)(1-x)\,dx=2/[r(r+1)^2(r+2)]$. For $r\ge2$ the second weight has the opposite leading term since the other clustered nodes are much larger than $c_2$. The order-three chain alone detects a residual linear in $\varepsilon$: only the second-stage quadrature fails to integrate $x$, so $6\mathbf b^\top\! A\mathbf c-1=-3b_2c_2^2$. Since $c_2^2=\varepsilon^{L+1}$, this is a nonzero constant times $\varepsilon$, to leading order. Together with the upper estimate this proves the residual is $\Theta(\varepsilon)$ **on this curve**.

For $p=5$, expansion of every coefficient and all 17 order conditions in $\mathbb Q(\varepsilon)$ gives the sharper constants in (1). The largest pole is in $a_{52}$, with residue $7/54$; the largest leading normalized order residual is $4/11$ on the grade-four extension of the two-leaf bush. With $\varepsilon=10^{-30}$ the maximum normalized defect is approximately $3.64\times10^{-31}$, and the largest entry about $1.30\times10^{29}$; all 17 defects were checked using exact rationals. In the all-cluster construction the same parameter required a first output weight of about $2\times10^{449}$.

**Verification scope.** In addition to the proof, the exact Hermite limit was checked on every tree through $p$ for $p=4,\ldots,12$ (12,898 equalities); the next chain is zero, whereas its exact-flow weight is nonzero. Ordinary rational examples contribute 12,242 checks at nonzero parameter, and the standalone five-stage calculation checks the leading terms of all poles and defects symbolically. The general proof was independently reviewed. These are not Lean certificates. This construction provides an upper trade-off bound, not an assertion of optimal growth over all possible tableaus or among schemes of exact order $p-1$.

## Replay

Place beside the preceding near-order packet (and its shared tree enumerator). Requires Python, SymPy and gmpy2.
```sh
OPENBLAS_NUM_THREADS=1 python -B three_fixed.py --jobs 2
OPENBLAS_NUM_THREADS=1 python -B five_exact.py
```
