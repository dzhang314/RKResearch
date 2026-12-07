# Conditional nonlinear relative coefficient sensitivity

Status: mathematical argument and exact rational primal/dual linear-program certificates, independently peer audited. This concerns first derivatives under specified linearized constraints on coefficient perturbations. It is not a finite coefficient-box residual certificate or a predictor of unconstrained floating-point rounding.

## 1. An intrinsic constrained derivative norm

Collect the nonzero tableau coefficients (the output weights and strictly lower-triangular entries) into a vector \(\mathbf x\). A relative perturbation has the form
\[
                   x_\alpha(\varepsilon)
                        =x_\alpha(1+\varepsilon\delta_\alpha).
\tag{1}
\]
Zero coefficients are frozen, so they can be omitted. For a tree \(t\) put \(w_t=\mathbf b^\top\Phi_t(A)\). Define the row of normalized relative derivatives by
\[
             (J_t)_\alpha\coloneqq
                         t!\,x_\alpha\partial_{x_\alpha}w_t.
\tag{2}
\]
The unconditional relative condition number is \(\|J_t\|_1\).

Suppose some elementary weights are required to stay fixed to first order. Let \(C\) have their derivative rows (2). In particular, taking every chain through the number of stages as a row of \(C\) imposes preservation of the entire stability polynomial to first order. Other rows can impose preservation of all lower-order conditions as well. Define
\[
       \kappa_{t\mid C}\coloneqq
          \max_{\|\boldsymbol\delta\|_\infty\le1,\ C\boldsymbol\delta=0}
                               |J_t\boldsymbol\delta|.
\tag{3}
\]
This measures the part of the coefficient sensitivity which is still possible after those specified constraints have been imposed.

**Duality.** Over the real numbers,
\[
          \kappa_{t\mid C}=
               \min_{\boldsymbol\lambda}
                        \|J_t-\boldsymbol\lambda^\top C\|_1 .
\tag{4}
\]
Both the maximum and minimum are attained. The bound from right to left holds for every \(\boldsymbol\lambda\), since \(C\boldsymbol\delta=0\) and the dual norm of \(\ell^\infty\) is \(\ell^1\). Equality follows by extending the linear functional \(J_t|_{\ker C}\) to the entire coefficient space with the same norm: such extensions differ from \(J_t\) by an element of the row space of \(C\). Equivalently, (4) follows directly from linear-program duality by imposing \(-1\le\delta_\alpha\le1\) and eliminating the two sets of nonnegative inequality multipliers.

In particular \(\kappa_{t\mid C}=0\) if and only if \(J_t\) belongs to the row span of \(C\). Multiplying the rows of \(C\) by nonzero numbers, discarding dependent rows, or choosing a different basis for the span does not change the quantity. Requiring more preserved weights can only decrease it. A single difference of a tree gradient and the corresponding chain gradient is an upper bound for the conditional norm, rather than necessarily its optimal value.

Every differentiable perturbation preserving the specified weights exactly has a tangent in \(\ker C\), and its derivative is bounded by (3) times the relative tangent norm. The converse need not hold at singular constraint sets: a vector satisfying only the linearized equations need not extend to a finite exact perturbation path. Thus (3) is deliberately a first-order definition.

The normalization and perturbation norm are the same as in the unconditional signed relative derivative; no ODE test distribution or choice of weighting between constraint rows is introduced. In applications the conditioning on linearized constraints is itself a modeling choice. Ordinary independent or deterministic coefficient rounding does not generally meet those constraints.

## 2. Even well-conditioned positive methods differ

The unconditional normalized condition number of every paid tree is exactly its order whenever all the tableau coefficients and weights are nonnegative, by homogeneity and the signs of the tree-weight monomials. The conditional norm (3) can distinguish such methods.

For a two-stage explicit order-two method with \(a_{21}=x>0\), the weights are \(b_2=1/(2x)\), \(b_1=1-b_2\). Preserve both chain weights. A relative direction in their kernel satisfies
\[
          \delta_{b_2}=-\delta_{a_{21}},\qquad
              b_1\delta_{b_1}=b_2\delta_{a_{21}} .
\]
Hence the allowed magnitude of \(\delta_{a_{21}}\) is
\(\min(1,|2x-1|)\); at \(b_1=0\) it is zero. The three-vertex bush has normalized relative derivative
\(3x\,\delta_{a_{21}}/2\) on this kernel. Its conditional principal sensitivity is exactly
\[
                    \frac{3x}{2}\min(1,|2x-1|).
\tag{5}
\]
In particular midpoint, Ralston2 and Heun2 have values \(0,1/3,3/2\), respectively, while all their paid chain condition numbers attain their minima.

At order three, take the positive Heun tableau with nonzero entries \(a_{21}=1/3,a_{32}=2/3\), \(\mathbf b=(1/4,0,3/4)^\top\), and the positive SSPRK3 tableau with \(a_{21}=1,a_{31}=a_{32}=1/4\), \(\mathbf b=(1/6,1/6,2/3)^\top\). Both satisfy all four order-three equations exactly. With every chain fixed, their three-vertex bush sensitivities are \(1/3\) and \(3/4\). These are exact values of (3), not estimates. For example, in the SSPRK3 coefficient order \((b_1,b_2,b_3,a_{21},a_{31},a_{32})\), the constraints and target are
\[
 C=\begin{pmatrix}
 1/6&1/6&2/3&0&0&0\\
 0&1/3&2/3&1/3&1/3&1/3\\
 0&0&1&1&0&1
 \end{pmatrix},\qquad
 J_t=(0,1/2,1/2,1,1/2,1/2).
\]
The primal direction \((1,1,-1/2,1,-1/2,-1/2)^\top\) and the dual multipliers \((-3/4,3/2,0)^\top\) attain the matching value \(3/4\) in (3) and (4).

The exact fourth-order comparisons are as follows. In each case the entire stability polynomial is held fixed to first order. The last two columns additionally preserve every lower-order elementary weight.

| Target weight vector | Classical RK4, chains | \(3/8\), chains | Classical RK4, chains and lower | \(3/8\), chains and lower |
|---|---:|---:|---:|---:|
| \(\mathbf c^{\odot2}\) | \(1/2\) | \(59/60\) | \(1/2\) | \(59/60\) |
| \(\mathbf c^{\odot3}\) | \(5/3\) | \(218/81\) | \(1/6\) | \(67/102\) |
| \(CA\mathbf c\) | \(4/3\) | \(17/12\) | \(2/3\) | \(28/27\) |
| \(A\mathbf c^{\odot2}\) | \(1\) | \(5/3\) | \(1/2\) | \(163/102\) |

The companion exact script generates the relative gradient rows by dual arithmetic. It selects an independent basis for the constraints, enumerates feasible bound-active coordinate systems of the kernel intersected with the unit box, and computes a rational primal direction and a rational dual certificate attaining the same value for every reported target. Every value can thus be checked by the two elementary equalities in (3)–(4) without trusting a numerical optimizer. The certificate file includes all the rows, directions and multipliers.

Preserving every paid order condition also gives a meaningful principal-error constraint. The Heun3 and classical RK4 supports have full column rank in their paid gradients, so (3) is zero for every principal tree under that constraint. In contrast, SSPRK3's largest conditional principal value is \(1\), and the \(3/8\) rule's is \(25/49\). This zero reflects rigidity of the **chosen nonzero coefficient support** under the paid linearized equations. It is not an assertion of zero coefficient-rounding error, or superiority in unconstrained numerical computations.

## 3. The bounded-abscissa mixed family has unbounded conditional sensitivity

The earlier five-stage exact-order-four family has
\[
 A=\begin{pmatrix}
 0&0&0&0&0\\
 1/2&0&0&0&0\\
 6/m&1/2-6/m&0&0&0\\
 0&-12/(m-12)&m/(m-12)&0&0\\
 1/2-2m^2&2m^2&0&0&0
 \end{pmatrix},\qquad
 \mathbf b=(1/6,1/3-m^{-3},1/3,1/6,m^{-3})^\top ,
 \qquad m>24 .
\tag{6}
\]
All its clocks lie in \([0,1]\), all output weights are positive, and it has the classical fourth-degree stability polynomial. Its signed and absolute chain condition numbers tend to their minima. Here we give a stronger assertion: the mixed fourth-order tree of weight \(\mathbf b^\top C A\mathbf c\) has unbounded sensitivity even among perturbations preserving the **whole stability polynomial and every lower-order condition exactly**.

Put
\[
                  q\coloneqq b_5a_{51}
                           =\frac1{2m^3}-\frac2m .
\tag{7}
\]
For a sufficiently small real \(\varepsilon\), multiply \(a_{51}\) by \(1+\varepsilon\), replace \(b_2\) by \(b_2-2q\varepsilon\), and multiply the entire fourth row by
\[
           r(\varepsilon)\coloneqq
              1-\frac{q\varepsilon/2+b_5a_{51}^2\varepsilon^2}{b_4}.
\tag{8}
\]
Replace \(b_4\) by \(b_4/r(\varepsilon)\) and adjust \(b_1\) to preserve consistency. All other coefficients are unchanged.

Scaling the fourth row and its output weight inversely preserves its contribution to every positive-length chain, since it has no successors and every chain vector is linear in its row. At the fifth stage, changing \(a_{51}\) changes its row sum while leaving every longer chain vector unchanged: the first stage has zero nonleaf weights and the fifth row only refers to stages one and two. The chain of two vertices changes by \(q\varepsilon\), exactly canceled by the change to \(b_2\) at clock \(1/2\). Changes to \(b_2\) affect no longer chain because its stage has zero vectors for chains of order at least three. The consistency adjustment to \(b_1\) does not affect any positive-length chain.

The only remaining lower-order condition is the three-vertex bush. Its weight changes at stage five by \(q\varepsilon+b_5a_{51}^2\varepsilon^2\), at stage two by \(-q\varepsilon/2\), and at stage four by \(b_4(r(\varepsilon)-1)\). These sum to zero by (8). Thus the complete stability polynomial and all order-at-most-three weights are preserved exactly, not merely to first order.

The relative tangent of this path at zero consists of
\[
 \begin{split}
  \delta_{a_{51}}&=1,\qquad
  \delta_{a_{42}}=\delta_{a_{43}}=-3q,\\
  \delta_{b_1}&=9q,\qquad
  \delta_{b_2}=-2q/b_2,\qquad \delta_{b_4}=3q ,
 \end{split}
\tag{9}
\]
with the others zero. Its norm is one: \(|q|<2/m<1/12\) and \(b_2>1/4\) give every other magnitude less than one.

At stage five the mixed-tree elementary weight changes by \(q m^2\varepsilon\). At stage four, both \(c_4\) and \((A\mathbf c)_4\) scale by \(r\), with the output weight scaling inversely, so its change is \(b_4(r-1)/2\). All other contributions are unchanged. The change in the normalized mixed-tree residual is therefore exactly
\[
             8q(m^2-1/4)\varepsilon
                          -4b_5a_{51}^2\varepsilon^2 .
\tag{10}
\]
In particular, the constrained sensitivity (3), with all the stated constraints imposed, obeys
\[
                      \kappa_{t\mid C}
                            \ge16m-\frac8m+\frac1{m^3}.
\tag{11}
\]
For sufficiently small negative \(\varepsilon\), the path also keeps all the clocks in \([0,1]\) and all output weights positive: the fifth clock increases from \(1/2\), while the fourth decreases from one. The direction (9) is consequently realized by finite exact perturbations, not merely by a formal tangent at a singular tableau.

The independent rational-function replay checks the tangent's unit bound, the vanishing of all its chain and lower-order derivatives, and the exact mixed derivative. It also checks all the finite equalities at \(\varepsilon=\pm1/(100m^2)\) identically in \(m\), including the positive-output and bounded-clock guards for the negative perturbation.

The earlier minimal-stage order-three and order-four examples provide analogous divergent conditional bush directions by explicit lower-triangular similarities preserving \(\mathbf1\), but (6)–(11) are stronger in that they keep the base clocks bounded and the output weights positive.

## 4. Respect for canonical stage reduction

The constrained norm (3) cannot increase upon merging identical Butcher weight-vector profiles and pruning unobservable stages. To see this, take any relative direction on the canonical quotient. Lift each change of a quotient coefficient to the original tableau by applying the same relative multiplier to every original coefficient in the corresponding class-to-class block (and likewise to each original output weight in a class). For a zero aggregate coefficient the block is left unchanged. Equitability is preserved by this lifting for every sufficiently small finite parameter, and the quotient of the lifted tableau is exactly the perturbed quotient.

Thus all corresponding elementary weights agree for the finite perturbed tableaux, and their first derivatives agree as well. The lifted relative direction has norm no greater than the quotient direction, even if many original entries cancel in an aggregate. Any linearized constraints on elementary weights satisfied in the quotient are therefore also satisfied by the lifted direction. This proves the claimed monotonicity of (3). Pruning dead stages admits the same lifting, leaving the unobserved coefficients unchanged.

The conditional norm remains a descriptor of specified coefficient perturbations, not a universal numerical error metric. Its useful role is to separate nonlinear sensitivity from first-order changes of the linear stability function and lower-order equations, while keeping the actual componentwise relative perturbation convention fixed.
