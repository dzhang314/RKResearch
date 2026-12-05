# Exactly p explicit stages suffice to approximate the order-p conditions arbitrarily closely

**Theorem.** For every integer $p\ge1$ and every $\delta>0$ there is a real, explicit, $p$-stage tableau such that
$$
 \max_{1\le |\tau|\le p}
 \left|\tau!\,\mathbf b^\top\boldsymbol\Phi_\tau(A)-1\right|<\delta. \tag{1}
$$
Its coefficients can be chosen rational. If $\delta\le1$, no tableau with fewer stages satisfies the strict inequality (1): the order-$p$ chain has elementary weight zero for fewer than $p$ explicit stages. Thus the **least stage count for arbitrarily accurate satisfaction of the ordinary order conditions is exactly $p$**.

This does **not** give a $p$-stage method of classical order $p$. For $p\ge5$ the classical exact stage barrier remains in force. Even when (1) holds with $\delta=10^{-29}$, the method can still have classical order only two. In particular this is not a construction of an eleven-stage, order-eleven method. The upper-bound construction below works simultaneously on every finite set of trees; its coefficientwise limit is the B-series of the **order-$p$ Taylor integrator**, whose weights are zero above grade $p$.

## Construction: integrate an interpolant of the available stages

The case $p=1$ is forward Euler. For $p\ge2$, choose $0<\varepsilon\le1/2$ and stage nodes
$$
 c_1\coloneqq0,\qquad c_i\coloneqq\varepsilon^{2^{p-i}}
 \quad(2\le i\le p). \tag{2}
$$
Let $\ell_{j,k}$ be the Lagrange cardinal polynomial for node $c_j$ among $c_1,\ldots,c_k$. Define the strictly lower-triangular tableau by
$$
 a_{ij}\coloneqq\int_0^{c_i}\ell_{j,i-1}(x)\,dx\quad(j<i),
 \qquad b_j\coloneqq\int_0^1\ell_{j,p}(x)\,dx. \tag{3}
$$
The row sums are the stated nodes, because the cardinal polynomials sum to one. The output quadrature integrates polynomials of degree at most $p-1$. In particular (3) satisfies the order-one and order-two identities **exactly** whenever $p\ge2$; it is not required to satisfy the order-$(p-1)$ identities exactly. Rational $\varepsilon$ gives rational nodes and a rational tableau.

## Proof: large interpolation coefficients do not destroy the limiting identities

We will show that every stage derivative has error $O(c_i^i)$ and that these errors contribute only $O(\varepsilon)$ to the output. Work with the order-one step on a tree test system: for each vertex $v$ of the chosen tree set $y_v(0)=0$ and $y_v'=\prod_{u\text{ child of }v}y_u$. Its exact solution for a subtree $\sigma$ of size $q$ is
$$
 y_\sigma(x)=x^q/\sigma!,\qquad y'_\sigma(x)=q x^{q-1}/\sigma!. \tag{4}
$$
Indeed, integration gives the tree factorial recursively. Applying an RK step to this system multiplies the integrated child stage values at the root; hence the numerical root output is **exactly** $\mathbf b^\top\boldsymbol\Phi_\tau(A)$, without any unmeasured higher-order remainder.

For $2\le j<i$, the Lagrange formula in (3) gives
$$
 |a_{ij}|\le
 \frac{2^{i-2} c_i^{i-1}}{c_j^{j-1}\prod_{k=j+1}^{i-1}c_k},\qquad
 |b_j|\le
 \frac{2^{p-1}}{c_j^{j-1}\prod_{k=j+1}^{p}c_k}\quad(2\le j\le p). \tag{5}
$$
The numerator factors on the first interval are bounded by $c_i$; on $[0,1]$ they are bounded by one. For indices $k<j$ each node difference has magnitude at least $c_j/2$, and for $k>j$ at least $c_k/2$. From (2), for $2\le j\le r\le p$ one has $c_j/\prod_{k=j+1}^{r}c_k=c_r$. Consequently
$$
 |a_{ij}|c_j^j=O(c_i^{i-1}c_{i-1})=O(c_i^{i+1}),
 \qquad |b_j|c_j^j=O(\varepsilon). \tag{6}
$$
No estimate for the first column is needed when propagating errors: the first stage derivative is exact.

We prove the stage-derivative estimate by induction on $i$, simultaneously for all components of the fixed test system. First suppose exact previous-stage derivatives are used to approximate $y_\sigma(c_i)$.

* If $q\le i-1$, (4) has derivative of degree at most $i-2$, and the stage quadrature is exact.
* If $q\ge i$, the exact value is $O(c_i^i)$. The derivative at the first node is zero. At any later earlier node $c_j$ its magnitude is $O(c_j^{i-1})=O(c_j^j)$, because $j\le i-1$. Thus (6) bounds its contribution by $O(c_i^{i+1})$.

Now restore the actual previous stage derivatives: by induction their errors are $O(c_j^j)$, and (6) bounds their propagated errors in the same way. Each stage **state** therefore has error $O(c_i^i)$. Its true components are bounded, so taking the finite product in the vector field shows the same estimate for its stage **derivative**. This also covers $i=2$ (no earlier perturbed stage).

At the output take first $q=|\tau|\le p$. The exact derivative in (4) is integrated **exactly** by the output quadrature. By (6), substituting the computed derivatives changes each of the finitely many summands by $O(\varepsilon)$. Thus the elementary weight is $1/\tau!+O(\varepsilon)$. For $q>p$ the exact root derivative is zero at node one and is $O(c_j^{q-1})=O(c_j^j)$ at every other node. Its quadrature and the numerical errors are both $O(\varepsilon)$, so the elementary weight tends to zero. This proves the claimed coefficientwise limit. The finitely many bounds for $q\le p$ imply (1). For the lower bound, $A^{p-1}=0$ when the tableau has fewer than $p$ explicit stages. ∎

## Why no fixed magnitude bound can work

The nodes are separated on purpose: a later stage extrapolates earlier samples to infer the next derivative. That process is mathematically possible but numerically ill-conditioned. It is implemented by enormous cancellations. For instance the very first output weight satisfies
$$
 b_1\sim\frac{(-1)^{p-1}}{p\,\prod_{j=2}^{p}c_j}
 =\frac{(-1)^{p-1}}{p}\,\varepsilon^{-(2^{p-1}-1)}. \tag{7}
$$
To see (7), factor $1/\prod_{j>1}(-c_j)$ out of its Lagrange integral. The remaining integrand tends uniformly to $x^{p-1}$. Equation (7) concerns **this particular construction**, not an optimal blow-up exponent. For any fixed $p$ the largest entry here is $O_p(\varepsilon^{-(2^{p-1}-1)})$ as well: (5) bounds the remaining columns by this order, and (3) gives the same bound on the first column.

More generally, when exact order $p$ is impossible in $p$ stages, every sequence approaching the exact order-$p$ vector must have unbounded tableau coefficients: a bounded real sequence would have a convergent subsequence, and continuity of the polynomial elementary weights would give a forbidden exact tableau. Thus a rigorous lower-bound search must not infer feasibility from small residual alone. Nor can one separate the exact order-$p$ weight vector from the entire $p$-stage weight image by a polynomial identity in the **weights alone**: any such identity is preserved on taking limits. This does not rule out a certificate in the actual tableau variables or one using a bound on their magnitudes.

The proof uses ordinary real limits. Because the weights here are rational functions of $\varepsilon$ over $\mathbb Q$, the same proof identifies their constant terms at zero in $\mathbb Q(\varepsilon)$ and, by continuity, yields the corresponding approximation over any ordered field of characteristic zero (choose $\varepsilon$ in that field, not necessarily rational for infinitesimal tolerances). This is not a finite-field topology claim.

## Exact checks and limits of the claim

* The replay computes **12,260** individual tree conditions over 31 rational tableaux, up to 11 stages. For $p=5$, $\varepsilon=10^{-30}$, all seventeen normalized residuals are certified by exact rational inequalities to be less than $2\times10^{-30}$; $|b_1|$ is about $2\times10^{449}$. This tableau does **not** have exact order three. For $p=11$, $\varepsilon=10^{-3}$, the maximum normalized residual is $0.001000901$ and $\log_{10}|b_1|\approx3067.96$. These coefficients would be unsuitable for a numerical IVP method.
* A separate symbolic replay in $\mathbb Q(\varepsilon)$ for stages 2–5 verifies that every nonzero residual through its target grade has **positive valuation**, as does each weight one grade higher relative to zero. This is independent of substitution at a small real parameter. A second researcher checked the all-orders exponents in (6). The mathematical proof above, not the finite replays, supplies the universal quantifier. There is **no Lean verification claim** in this packet.
* The statement is about unconstrained real tableaux (and an explicit rational family), not nonnegative, normalized-in-size, low-storage, or exactly order-$(p-1)$ tableaux. On any fixed coefficient box a strict residual gap can remain. For background on exact, rather than approximate, order barriers, see [Butcher's account of explicit stage requirements](https://doi.org/10.1017/S1446181109000030). No priority claim relative to the literature is made.

Related but distinct: [one fixed order-four B-series whose exact finite-grade realizations need more and more stages](../erk-coalescing-stage-realization). There the approximating four-stage tableaux have exact order four; here the target is the genuine exact-flow order vector for arbitrary $p$.

## Replay

Place next to the shared high-order tableau/tree routines. Requires Python, gmpy2 and SymPy. The numerical-size columns are finite summaries of exact rationals; individual normalized defects are hashed in canonical tree order. Only the compact summaries are stored.
```sh
OPENBLAS_NUM_THREADS=1 python -B near_order.py --jobs 2
OPENBLAS_NUM_THREADS=1 python -B valuation_audit.py
```
