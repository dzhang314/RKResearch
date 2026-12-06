# Canonical chain-weight coordinates for derivative-access RK maps

The preceding global Newton representation reduces the cancellation of the separated local-jet representation, with a cost in extra scalar operations. There is another particularly natural basis: the normalized Butcher weight vectors of chains. In this basis the integration matrix is a simple shift and the output weights are small, independently of the intricate tableau construction. We examine whether this algebraic simplification also improves numerical implementation.

**Result.** The normalized chain basis is exact and gives a bounded small-step implementation of the same lifted maps. It removes the large coefficients from both the stage matrix and the output row, but shifts some complexity to the multiplication tensor and the change of basis. On the frozen 37-model panel, a direct chain-basis implementation has no systematic arithmetic advantage over the preceding global Newton evaluator and is substantially more scalar work. A hybrid that evaluates nonlinearities in Newton coordinates while using chain coordinates for the integration operator has almost the same work as global Newton, but again no systematic gain. The chain basis is therefore primarily an algebraic simplification, not a recommended replacement of the fast global representation on the present evidence.

## 1. The canonical basis

For an explicit \(p\)-dimensional stage algebra denote the normalized chain weights by
\[
                \mathbf k_j\coloneqq j!\,A^j\mathbf1,
                \qquad 0\le j<p .
 \tag{1}
\]
The tall order condition of the lifted order-\(p\) map gives \(\mathbf b^T\! A^{p-1}\mathbf1=1/p!\). Strict lower triangularity makes its unique adjacent path nonzero, so all the diagonal coefficients of the triangular chain-weight matrix are nonzero. Thus (1) is a basis in the lifted coordinates as well as for an ordinary full-degree tableau. It puts the integration and output conditions in their particularly simple form
\[
 A\mathbf k_j=\frac{\mathbf k_{j+1}}{j+1}\quad(j<p-1),\qquad
 A\mathbf k_{p-1}=0,\qquad
 \mathbf b^T\mathbf k_j=\frac1{j+1}.
 \tag{2}
\]
For an ordinary method with a different stability polynomial, the last formula is instead \(j!\) times the coefficient of \(z^{j+1}\). This canonical identification of the linear part underlies the sibling full-chain identifiability theorem. It does not replace the nonlinear multiplication data.

For the weighted-mean split with head length \(q\), one middle clock and \(p-q-1\) final derivatives, the exact stage simplifying conditions give \(A\mathbf c^{\odot j-1}=\mathbf c^{\odot j}/j\) for \(1\le j\le q\). Consequently
\[
                       \mathbf k_j=\mathbf c^{\odot j}\quad(0\le j\le q).
 \tag{3}
\]
The global Newton basis has \(N_j(t)=t^j\) for the same indices, as the first \(q\) clocks are zero. The chain-to-Newton matrix \(B\), whose columns express (1) in those global coordinates, is therefore the identity on the head and singleton columns. The remaining columns lie in the corresponding suffix ideals; \(B\) and \(B^{-1}\) are lower triangular and have only a nontrivial final-block change of basis. All their entries are exact rational constants for these splits, independent of the integration step.

## 2. Bounded scaling and two implementations

As before scale the basis element at index \(j\) by \(h^{\ell_j}\) with \(\ell_j=\min(j,q+1)\). The suffix of chain elements starting at any index spans the same ideal as the Newton suffix. Hence the coefficient of \(\mathbf k_i\) in \(\mathbf k_j\odot\mathbf k_k\) vanishes for \(i<\max(j,k)\). More importantly, if \(j+k\le q\), equation (3) gives the exact product \(\mathbf k_{j+k}\). Therefore every nonzero multiplication coefficient in the scaled basis is multiplied by a nonnegative power
\[
                               h^{\ell_j+\ell_k-\ell_i}.
 \tag{4}
\]
Indeed if \(j+k\le q\) the exponent is zero on the sole nonzero index. Otherwise \(\ell_j+\ell_k\ge q+1\ge\ell_i\). All scaled multiplication constants extend boundedly to \(h=0\). The stage coefficients also do, by (2); at stage coefficient \(i>0\) the state is simply \(h^{1+\ell_{i-1}-\ell_i}/i\) times the preceding slope coefficient. The output weights are \(h^{1+\ell_j}/(j+1)\). No matrix row accumulation is needed for the stage integration in these coordinates.

A **native tensor evaluator** computes every algebra multiplication using the chain-basis structure constants. The rational and positive-square-root coefficient recurrences from the previous Newton study depend only on the lower-triangular algebra flag. They apply here as well: the diagonal multiplication coefficient of any element at a stage equals its value at that stage's character, and the square-root coefficient satisfies the same scalar quadratic (or linear equation at a repeated node). The entire-function and logarithm algorithms in the preceding analytic packet also apply without modification of their mathematical formulas: the element products \(\prod_{i<j}(v-v(d_i))\) are in the suffix ideals, independently of the chosen triangular basis. The primary multiplication row is now obtained from the chain tensor, not the fast Newton recurrence.

A **hybrid evaluator** computes the integration shifts from (2) in chain coordinates, transforms each newly available state coefficient to Newton coordinates by the corresponding row of \(B\), evaluates the right-hand-side expression by the preceding fast global Newton algorithm, and converts its next slope coefficient back with \(B^{-1}\). Because the nontrivial block of both matrices lies wholly in the final block where \(\ell_j=q+1\), no negative power of \(h\) enters these conversions. The transforms are causal, with a total added scalar cost quadratic in the final-block length per state component, not per right-hand-side operation.

The finite algebraic arguments of the previous packets therefore prove boundedness and absolute \(O(hu)\) increment implementation error for both representations at fixed order, on compact analytic domains with branch margins and correctly rounded primitives and no range loss. This is derivative-access arithmetic, not a way to evaluate the same maps with only ordinary black-box function samples.

### Exact coefficient trade-off

The integration matrix and unscaled output coefficients in (2) now have absolute magnitudes at most one at every order. However the multiplication tensor and conversion matrices become larger. For balanced orders 16 and 20 the maximum absolute unscaled multiplication coefficient is:

| Order | Global Newton | Normalized chain |
|---:|---:|---:|
| 16 | \(1638/17\approx96.35\) | \(321592/1485\approx216.56\) |
| 20 | \(352\) | \(3888956/5733\approx678.34\) |

The chain-to-Newton matrix has maximum about \(4.45\times10^5\) at order 16 and \(1.28\times10^7\) at order 20, while its inverse has maximum one. These are basis-specific coefficient observations, not invariant condition numbers. They already suggest that simply minimizing the integration coefficients does not minimize the difficulty of the entire computation. At the no-final-block split, both bases coincide.

The exact replay verifies all 37 balanced/no-final-block tables through order 20, the identities (2),(3), the multiplication support and scaling, and 48 full rational one-step comparisons between the native and hybrid algorithms and the independent separated evaluator, with literal equality.

## 3. Numerical same-map comparisons

Use the existing set of 37 benign application formulations and their 74 dyadic starting states. No new equation or reference data is added. At orders 8 and 16 use balanced splits and the two previous steps \(H/2,H/512\), with the earlier independently converged true-flow references. At balanced order 16 also use the larger steps \(H,2H\) with only same-map arithmetic references. All evaluations are at 11,24,53,113 significand bits and compare three representations of the exact same lifted map: fast global Newton, native chain tensor, and hybrid.

For all 444 high-precision groups, evaluations at 576 bits agree with the independent separated map to better than \(2^{-569}\) in the specified norm. All 1,776 lower-precision three-way cells complete without guards and resolve above the comparison floor. In the true-reference runs, implementation errors are normalized by the true-flow increment and total local errors are also retained; in the stress runs the normalization is by the intended high-precision increment and no true-flow error is claimed. The implementation error includes coefficient storage, scalar arithmetic, and the analytic divided-difference series with its unit-roundoff tail allowance.

The native and hybrid chain implementations give literally equal rounded increment vectors in **1,775 of 1,776** cells. Each agrees literally with the global Newton increment in 1,214 cells. At finer steps and lower precisions most differences vanish at the ordinary output precision, even though the coordinate arithmetic differs. In every order/step/precision stratum the median arithmetic-error gain versus the global evaluator is zero, except for a small loss of about .007 bits at order 16, 113 bits, step \(2H\). Both gains and losses occur among individual nonidentical outputs. There is no evidence of a systematic improvement from chain coordinates.

Median core scalar work relative to fast global Newton is about 2.54 times at order eight and 4.98 times at order sixteen for the native tensor implementation. The hybrid has approximately the same cost at order eight and about 1.018 times the cost at order sixteen. Operation-count conventions are the same as in the previous packets, with the analytic primitive count and exact tail-selection iterations retained separately and coefficient setup/casts, guard checks and memory overhead excluded. This is not a wall-time comparison.

Thus the chain basis makes the linear operator particularly transparent, but the complexity of evaluating the nonlinear algebra is not eliminated. The previous fast global Newton implementation remains preferable on the current test evidence. No larger-step stability, universal precision advantage, new stage-bound theorem from these experiments, or equal-work claim is intended.

## Reproduction

`chain.py` gives exact construction and replay; `compare.py` reuses the frozen prior references; `analyze.py` emits compact strata and work counts. The selected two-application replay reproduces the complete map and work receipts. Only canonical compressed comparison and summary files are retained in the manifest, not the redundant per-case working caches.
