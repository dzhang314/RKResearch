# Higher-order RK truncation: linear remainder and weak nonlinear visibility

**Recommendation.** Keep the all-tree maximum relative principal defect and its chain specialization. Record the linear order and full stability polynomial, which settle principal chain zeros/ties without introducing a fitted step size. Three natural full-remainder norms add almost no method distinctions in the 26-tableau order-five-to-eight inventory. The maximum relative defect among *branched* trees happens always to be attained by a tree with one branching vertex in this inventory, but this is not a theorem about arbitrary RK methods. A constructive counterexample is included.

The [earlier tree-visibility investigation](../erk-accuracy-measures-tree-visibility/) explains why no single scalar can universally rank nonproportional principal residuals. This packet extends that fact to finite-step linear solves and weak nonlinearity, then develops a quantitative way of checking whether application cases have genuinely different leading truncation-error geometry. It does not treat calibration ODEs as applications or rerun the benchmark trajectories.

## The exact linear hierarchy and the limitation of scalar scores

For an explicit RK method of classical order $p$, write its entire linear error function as

$$
E(z)\coloneqq R(z)-e^z=\sum_{k>p} \frac{r_k}{k!}z^k,
\qquad r_k\coloneqq k!\,\mathbf b^{\mathsf T}\! A^{k-1}\mathbf1-1 .
\tag{1}
$$

The strict lower-triangular matrix $A$ gives $r_k=-1$ beyond the polynomial degree. The *linear order* is the largest $l$ for which the chain order conditions through $l$ hold. On a constant autonomous affine vector field, only chain elementary differentials survive. The signed list of coefficients of (1) through the stability-polynomial degree and the known common exponential tail specify the whole error function. If needed, compare the first nonzero coefficient at order $l+1$, instead of declaring a method with $r_{p+1}=0$ an exact linear integrator.

There is a uniform small-radius guarantee. Put $n=p+1$. For any $0<|z|\le \rho\le1$,

$$
\left|\frac{E(z)}{z^n}-\frac{r_n}{n!}\right|
\le \rho \sum_{k>n}|r_k|/k! .
\tag{2}
$$

Thus if two methods have distinct absolute first residuals, choose $\rho$ so the sum of their two bounds is smaller than the difference of the leading absolute coefficients. Throughout that punctured disk the smaller principal chain defect wins. If the leading magnitude ties, the sign and higher coefficients can matter; if it vanishes, the next nonzero order matters. There is no analogous radius-free finite-step ranking.

For example, use four explicit stages with $a_{21}=a_{32}=a_{43}=1$, all other entries zero, and weights

$$
\mathbf b\coloneqq (1/2,\ 1/2-a,\ a-b,\ b)^{\mathsf T}.
\tag{3}
$$

Every such tableau has classical order exactly two: $\mathbf b^{\mathsf T}\mathbf c=1/2$, but $\mathbf b^{\mathsf T}\mathbf c^{\odot2}=1/2\ne1/3$. The stability polynomial is $1+z+z^2/2+az^3+bz^4$. The choices $(a,b)=(1/6,0)$ and $(1/6,1/24)$ agree on *all* elementary weights through order three but have linear orders three and four respectively. No principal truncation norm can distinguish them.

Also compare $(1/6,0)$ with $(1/8,0)$. At $z=-1/4$ both are absolutely stable and the first is more accurate: the alternating-series remainder of the degree-three Taylor polynomial is smaller than $|z|^4/24$, while the second raises that polynomial by $|z|^3/24$, more than twice that remainder. At $z=-2$ the two stability values are $-1/3$ and $0$; both still lie in the closed unit disk, and the **second** is closer to the strictly positive $e^{-2}$. Larger linear order does not imply uniformly better finite stable-step accuracy.

## Three natural full-remainder candidates

A unit dimensionless reference scale allows three simple functionals without a *fitted* radius:

$$
\begin{aligned}
U_1^{}&\coloneqq \frac{\sum_{k>p}|r_k|/k!}{\sum_{k>p}1/k!},\\
U_2^2&\coloneqq \frac{\sum_{k>p}r_k^2/(k!)^2}{\sum_{k>p}1/(k!)^2},\\
U_G^2&\coloneqq \frac{\sum_{k>p}r_k^2/k!}{\sum_{k>p}1/k!}.
\end{aligned}
\tag{4}
$$

Each equals one for the classical order-$p$ Taylor polynomial. $U_1$ normalizes the absolute coefficient majorant at unit radius. $U_2$ is the normalized RMS error on the complex unit circle by orthogonality of Fourier modes. $U_G$ is the normalized RMS under the rotationally invariant probability density $\pi^{-1}e^{-|z|^2}$ on the plane: the squared Gaussian norm of $z^k$ is $k!$. The chosen unit distribution or radius remains a mathematical modeling choice, not a theorem about workload frequency. A full-plane supremum normalized by the exact exponential-growth bound is less useful: the positive real asymptotic tail tends to one regardless of the polynomial.

No infinite approximations are required for within-order comparisons: subtract the common squared or absolute norm of the order-$p$ Taylor polynomial and the differences become finite sums of rationals. The script uses these exact differences for rankings. Positive real displays are evaluated with 192-bit arithmetic; the omitted series tail after grade 159 is negligible at orders 2–8.

On the independently sourced higher-order tableau inventory, only two of 26 methods have linear order strictly higher than their classical order. They are the sixth-order Dormand–Prince 6(5) and Verner 6(5) outputs. Both have precisely the order-seven Taylor stability polynomial. There are 25 distinct stability polynomials among the 26 methods (12 at p5, 5 at p6, 4 at p7, 4 at p8). Over all 91 distinct-polynomial and between-family pairs of equal order, comparing $U_2$ changes zero strict rankings from the principal chain score, $U_1$ and $U_G$ each change one. None distinguishes a previously tied pair with different polynomials. Thus these elegant norms do not yet justify a new default score. They remain available for stress cases; the additional order beyond the principal term is an exact structural fact, not a measured frequency in arbitrary RK families.

## A weak-nonlinearity filtration of the tree errors

Let $f_\epsilon(y)=My+a+\epsilon g(y)$. Write $B(t)$ for the number of vertices of a rooted tree $t$ with at least two children. By the recursive definition of elementary differentials, every such vertex contributes a tensor derivative of $f_\epsilon$ of order at least two and hence a factor $\epsilon$. Thus

$$
F_t(f_\epsilon)(y)=\epsilon^{B(t)}G_t(\epsilon,y),
\tag{5}
$$

where $G_t(\epsilon,y)$ is polynomial in $\epsilon$ at each fixed point. The chain is the only order-$n$ tree with $B=0$. Exactly one branching vertex controls the first nonlinear correction (the chain's own dependence on $\epsilon$ must also be included). More generally, trees forbidden by the polynomial degree of $g$ are absent entirely.

This statement can be made sharp, rather than only an upper bound. In the earlier tree-isolation construction give each vertex its product of child coordinates as derivative, now multiplied by $\epsilon$ exactly when that vertex branches. Induction gives its exact root value $\epsilon^{B(t)}h^{|t|}/t!$ and its RK root value $\epsilon^{B(t)} h^{|t|}\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)$. The relative principal defect normalized by the *unscaled* calibration output is exactly the absolute relative tree defect times $|\epsilon|^{B(t)}$. Define

$$
D_j\coloneqq\max_{|t|=p+1,\ B(t)=j}
\left|t!\,\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)-1\right| .
\tag{6}
$$

Then $\max_j |\epsilon|^jD_j$ is the exact worst such calibrated defect. This is a theoretical description of sensitivity to weak nonlinearity, not an empirical weighting of all ODE classes. The number of branching vertices is at most $\lfloor (|t|-1)/2\rfloor$. Also height is at most $|t|-B(t)$ because a longest path omits at least one leaf for every excess child count, and that count is at least the number of branching vertices.

| order | tableaux | all-tree max equals chain | branched max equals one-branch max | branch-count ≥2 realizing strict maximum over some 0<ε<1 |
|---:|---:|---:|---:|---:|
| 5 | 12 | 9 | 12 | 0 |
| 6 | 6 | 3 | 6 | 0 |
| 7 | 4 | 4 | 4 | 0 |
| 8 | 4 | 3 | 4 | 0 |

Every entry is computed by exact rational arithmetic over all principal trees. In particular, the observed branch-count maximum requires only the chain and once-branched trees on this method sample. This profile is not proven sufficient for any restricted-stage family. The one-branch value is not a replacement for $D_{\rm all}$ on unseen tableaux.

**Exact counterexample, and a general construction.** Fix a grade cutoff $n$. Consider $n$-stage ERK tableaux with output weight $\mathbf e_n$ and all strict lower-triangular entries independently chosen from $\{0,1\}$. Their evaluations of the trees of orders $1$ through $n$ span the full rational coordinate space. To prove this, regard each elementary weight as a polynomial in the entries of $A$, reduced modulo $a_{ij}^2=a_{ij}$. Any tree of order $k$ can be injectively labeled by stage indices with root $n$ and each parent larger than each child. The corresponding square-free monomial has degree $k-1$ and its labeled edge set determines that tree. No other tree of that grade contains the monomial: to use all $k$ indices its labeling must also be injective. Lower grades have smaller degree. In a putative linear relation, compare the distinct monomials of the largest remaining grade to eliminate all coefficients at that grade, and proceed downward. Multilinear polynomials that vanish on the Boolean cube vanish identically, so the evaluation vectors span.

Take a rational basis of these finitely many evaluation vectors. Combine their tableaux by forming a block-diagonal matrix and place the desired linear-combination weights on their last stages. All elementary weights then equal the corresponding linear combination. This realizes any desired rational elementary weights through $n$. One may prescribe all exact weights through $p$, and only one nonzero defect at order $p+1$. In particular, the replay builds an 85-stage order-four ERK tableau with linear order five and relative branch profile $(D_0,D_1,D_2)=(0,0,1)$. The empirical one-branch maximality cannot be elevated to a general theorem. Neither this construction nor the toy calibration equations should count as independent application evidence.

## Checking genuine problem-side diversity

Application family and mathematical subtype are useful, but labels alone can conceal similar principal-error geometry. There is also a direct quantitative criterion.

For a smooth vector field at a chosen state, form the matrix $L$ whose column for tree $t$ of order $n$ is $F_t(y)/(t!\sigma(t))$, measured in the stipulated state metric. For the signed relative residual vector $\mathbf r$ of a tableau, the principal error coefficient is precisely $L\mathbf r$; its squared norm is $\mathbf r^{\mathsf T}L^{\mathsf T}L\mathbf r$. If $L\ne0$, define

$$
Q\coloneqq L^{\mathsf T}L/\operatorname{tr}(L^{\mathsf T}L).
\tag{7}
$$

Two such forms being equal means their principal squared errors differ by only a tableau-independent scale, for *all* tableaux. Conversely, proportional quadratic forms have the same normalized matrix by polarization. Since the preceding construction attains arbitrary rational residual vectors with enough stages, distinct forms really do encode different possible method comparisons, not merely directions unreachable by RK methods. The Frobenius cosine between two trace-normalized forms tests this geometry without regard to total derivative magnitude. Diagonal trace mass grouped by branch count indicates what parts of the tree space the problem can see. These are **problem-side diagnostics**, not additional intrinsic tableau measures.

Affine coordinate changes (with the metric transformed consistently), uniform time scalings, and adjoining passive affine-dependent variables preserve the exact numerical RK map or its affine projection. In particular, if $g(x)=\lambda P^{-1}f(Px+a)$ then its elementary differential of order $n$ equals $\lambda^nP^{-1}F_t(f)(Px+a)$, so the normalized form (7) is invariant in corresponding output metrics. Accordingly, mere unit conversions or duplicated coordinates are rounding/representation controls, not new truncation mechanisms. Nonlinear coordinate changes need not preserve RK stages; they are meaningful sensitivity experiments, but not new physical applications. Similarly, an affine invariant subspace is preserved by explicit RK stages when each vector field value is tangent to it. An apparent high-dimensional model can reduce exactly to a simpler problem on a chosen initial manifold. The normalized form is undefined if all these differentials vanish; such cases provide no principal-error information at that point.

### A tested diversity diagnostic

The script uses 15 of the existing higher-order benchmark's polynomial cases, not additional ODEs. Their jets up to grade nine are computed exactly by rational Jacobian and bilinear Hessian contractions; the stated state metric undoes the component scaling in the unit-change control. Values of (7), effective rank, and cosine use floating-point evaluation. Exact rational principal-error contractions are reported as display numbers for comparison with finite-step scores. This is an initial-state diagnostic, not a global trajectory predictor.

For order five (grade six):

| Case | Chain trace mass | One-branch mass | Two-branch mass |
|---|---:|---:|---:|
| Euler top, m=1/4 | .056 | .625 | .320 |
| Kaps, k=4 | .660 | .328 | .012 |
| Kaps, k=96 | .515 | .485 | <.001 |
| Lorenz, first starting regime | .901 | .099 | <.001 |
| Lorenz, second starting regime | <.001 | .128 | .872 |
| compartment exchange, physical units | .312 | .669 | .019 |
| viscous Burgers, N=32 | .936 | .063 | .001 |
| viscous Burgers, N=64 | .982 | .018 | <.001 |
| linear cascade | 1 | 0 | 0 |

The two Lorenz initial-state forms have cosine .0075 at grade six (and .00056 at grade nine): the same equation can supply genuinely different local differential structures. By contrast, the physical and unit-scaled compartment-exchange forms coincide to displayed precision, as predicted by affine equivariance. The two linear cascades have the exact chain projector; the initial HIRES transient is also essentially the chain projector despite the globally nonlinear equation. The Burgers grid pair overlaps .991 at grade six and .909 at grade nine. These are meaningful controls and stress regimes, but not new independent model families. No cutoff for distinctness was fitted.

This diagnostic should supplement, not replace, source-based mathematical and application categories. It sees only the principal local error and thus cannot deduplicate affine problems with different finite-step stiffness, long-time propagation, invariants or finite precision. It can explain why a purportedly broad benchmark is overrepresenting the same principal error direction. For meaningful workload coverage compare families and regimes separately; rank comparisons should withhold full families, not random replicated grids or initial states.

## Reproduction

The source `hierarchy.py` reads the higher-order benchmark's rational tableaux (tables.py and published-tableaux.json) and the earlier published domain holdout, and performs exact tree and chain checks. The source `counterexamples.py` verifies both explicit polynomial examples and constructs the Boolean-evaluation basis. The source `jet_fingerprint.py` reads the higher-order benchmark's case definitions and verifies polynomial right-hand sides against an independent evaluator at the initial state. No trajectory runs are needed.

```sh
python hierarchy.py /path/to/higher-order-benchmark /path/to/ai-generated/research
python counterexamples.py
python jet_fingerprint.py /path/to/higher-order-benchmark
```

The higher-order benchmark agent's directory and its source snapshots are the inputs; subsequent additions may change the counts. See the source hashes and small text receipts. Generated JSON profiles and Gram comparisons can be regenerated and need not be committed. Dependencies are the original Python benchmark dependencies and gmpy2. This packet contains proofs and exact arithmetic replays, not Lean-checked results or a stage-count advance.
