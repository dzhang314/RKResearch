# Canonical path and stability-perturbation conditioning: arithmetic validation

We compute the absolute path and aggregate first-order stability-perturbation profiles of the broad exact tableau panel used in [scalar minimax](../erk-accuracy-scalar-minimax-profile/README.md). All canonical stage quotients are certified. We then test these profiles solely against **arithmetic error after coefficient and input storage** in existing MPFR and native IEEE calculations.

These are useful mathematical conditioning concepts, not direct roundoff predictions. They flag some extremely ill-conditioned high-order methods, but commonly overpredict arithmetic-error contrasts among ordinary methods. Canonical scores cannot determine the arithmetic of an arbitrary equivalent realization, even when every stored coefficient is exact. No new default accuracy column, ODE workload, application count, truncation predictor claim or ordinary stage-count bound is warranted.

## 1. Exact profiles without enumerating paths

For an explicit tableau, the absolute output path polynomial is

\[
 W_{A,\mathbf b}(x)\coloneqq
 |\mathbf b|^T(I-x|A|)^{-1}\mathbf1.
 \tag{1}
\]

Absolute values are entrywise. For a normed-space step with additive stage-slope errors of norm at most \(\varepsilon\), exact coefficients and other operations, and an \(L\)-Lipschitz right-hand side on the relevant region, the increment error is bounded by \(h\varepsilon W(hL)\). This explains why \(W(1)\) is a meaningful fixed-reference number, and also why it need not correspond to actual arithmetic at small \(hL\). The bound and canonical minimum property are proved in the companion [canonical conditioning theorem](../erk-canonical-conditioning-polynomials/README.md).

Independently perturb every tableau coefficient \(e\) by its relative multiplier \(1+u_e\). Let \(\mathcal R(\mathbf u,z)\) be the resulting stability polynomial, and define

\[
 D_{1,\ell}\coloneqq
 \sum_e\left|[z^\ell]\frac{\partial\mathcal R}{\partial u_e}(0,z)\right|.
 \tag{2}
\]

For fixed \(\ell\), \(\varepsilon D_{1,\ell}\) is the largest absolute first-order change in that stability coefficient when \(|u_e|\le\varepsilon\). Thus \(\max_\ell D_{1,\ell}\) measures the coefficient maximum norm of first variation; \(\sum_\ell D_{1,\ell}\) bounds its sum norm and its magnitude on the unit complex disk. The companion theorem establishes canonical coefficientwise minimality among ordinary Butcher realizations of the same entire elementary-weight series.

For computation, introduce the forward-stage and backward-output polynomials

\[
 P_i(z)\coloneqq1+z\sum_{j<i}a_{ij}P_j(z),\qquad
 Q_i(z)\coloneqq zb_i+z\sum_{j>i}a_{ji}Q_j(z).
 \tag{3}
\]

Then

\[
 \frac{\partial\mathcal R}{\partial u_{b_i}}(0,z)=zb_iP_i(z),\qquad
 \frac{\partial\mathcal R}{\partial u_{a_{ij}}}(0,z)=za_{ij}Q_i(z)P_j(z).
 \tag{4}
\]

The second identity follows by perturbing the stage-\(i\) argument by \(za_{ij}P_j\) to first order, then transferring that change to the output via \(Q_i\). Equivalently, differentiate the inverse in \(1+z\mathbf b^T(I-zA)^{-1}\mathbf1\). These recurrences compute (2) by polynomial convolution, without enumerating paths or all relative perturbation monomials.

Summing the signed derivative polynomials in (4) gives \(zR'(z)\): scaling every coefficient by a common factor replaces \(z\) by that factor times \(z\). Summing absolute path products gives the other bound, since each path of length \(\ell\) in coefficient indices contributes \(\ell\) times. Thus

\[
 \ell|[z^\ell]R(z)|\le D_{1,\ell}
 \le\ell[x^{\ell-1}]W(x).
 \tag{5}
\]

All the signed derivative identities and inequalities are checked in the replay.

## 2. Certified canonical stage reduction

Process the strictly lower-triangular rows in increasing stage order. Maintain the classes of earlier stages with identical complete weight series. For each new row, sum its coefficients within each earlier class. Merge with an earlier class precisely when its signature equals that earlier signature, padded by zeros.

The criterion is exact over the reals. Distinct earlier series give a separating unital coordinate algebra: products of weight vectors are weight vectors of rooted sums. Their span contains the unit and is closed under coordinatewise multiplication, so finite polynomial interpolation gives each class indicator. Different row signatures then differ on some earlier extension weight; equal signatures give identical extension weights, and hence identical weights on all trees. Induction proves the criterion. Aggregate output weights and delete any stage without a nonzero path to an output stage with nonzero weight. Pruning cannot change the signature of a live stage, because any edge from a dead stage to a live stage is zero. The general [minimal-realization theorem](../rk-tree-stump-minimal-realization/README.md) identifies the result as a canonical minimum realization.

For rational tableaux all equality checks are exact. For algebraic tableaux row sums and merges are exact in the previously certified coefficient algebra, and each claimed distinct signature has an actual real difference certified by an Arb interval excluding zero. We do not presume independence of distinct algebraic representations. For isolated-root data only exact singleton interval equality establishes a merge. Disjoint intervals establish distinctions. Definite and possible nonzero-edge graphs give the same live sets for all tested entries. The quotient relations, aggregated weights, stability-polynomial equality and coefficientwise profile inequalities are checked; algebraic magnitudes are rigorously enclosed.

The panel comprises 68 source entries, 67 literal representations (He–Huang QD4 equals classical RK4). All 68 canonical quotients are certified. Twenty-two entries reduce their stage count. Only eight decrease \(W(1)\), all extrapolation or doubling controls, by approximately .04–18.27%; the same eight decrease \(\sum_\ell D_{1,\ell}\), and four Euler extrapolation entries decrease \(\max_\ell D_{1,\ell}\). Named external methods' profiles are unchanged by dead-stage pruning.

Selected scores:

| Tableau | Supplied → reduced stages | Canonical W(1) | Canonical max D₁ | Canonical sum D₁ |
|---|---:|---:|---:|---:|
| Classical RK4 | 4 → 4 | 1.70833 | 1 | 2.66667 |
| 3/8 RK4 | 4 → 4 | 2.375 | 1.5 | 3.33333 |
| Cash–Karp5 | 6 → 6 | 2.60427 | 1.37879 | 3.60219 |
| Dormand–Prince5 | 7 → 6 | 24.4890 | 17.5604 | 26.6777 |
| Stepanov10 | 15 → 15 | 17.5254 | 3.24411 | 8.64996 |
| Feagin10 | 17 → 17 | 13.7596 | 3.76374 | 10.4316 |
| Baker10-nearby | 21 → 21 | 36.1487 | 11.4035 | 24.8312 |
| Feagin12-nearby | 25 → 25 | 30.1577 | 12.9937 | 22.1239 |
| Ono12 | 25 → 25 | 243.165 | 97.6853 | 140.335 |
| He–Huang QD12 | 32 → 32 | 7.46684 | 3.36488 | 7.00909 |
| Project ERK11 minimum17 | 17 → 17 | 6242.484 | 1613.687 | 2537.205 |
| Project ERK11 offmesh20 | 20 → 20 | 5695.946 | 629.214 | 1215.548 |
| Project ERK11 weighted23 | 23 → 23 | 22,265,132 | 1,958,817 | 5,341,000 |
| Project ERK12 upper20 | 20 → 20 | 1,193,806 | 409,937 | 539,954 |

The large values indicate potential conditioning at the chosen scale, not an observed roundoff error or attained convergence order. The exact nearby reconstructions retain their earlier qualifications.

## 3. An exact obstruction to universal arithmetic prediction

Even when coefficient storage error is identically zero, canonical profiles cannot determine actual roundoff. Take binary round-to-nearest-even with \(q\ge4\) significand bits, and put \(M=2^{q-1}\). Duplicate forward Euler's identical stage, with \(A=0\) and weights

\[
 (M+1,-M). \tag{6}
\]

Both weights are exactly representable and sum to one, so the entire elementary-weight series is forward Euler's. Its canonical \(W(1)\), maximum \(D_1\), and sum \(D_1\) are all one. All three raw scores of the supplied realization equal \(2M+1\).

For \(f(y)=3/2\), \(h=1\), and separate rounded products, both slopes are exact. The positive product is \(3M/2+3/2\), exactly halfway between representable integers \(3M/2+1\) and \(3M/2+2\); ties-to-even gives the second. The negative product is exactly \(-3M/2\). Their computed sum is exactly 2, instead of \(3/2\). The arithmetic error is \(1/2\) at arbitrary precision, with normalized error \(2^q/3\) in units of unit roundoff times exact increment. Canonical forward Euler is exact. Conversely, the same supplied realization for constant \(f(y)=1\) computes the increment exactly despite arbitrarily large raw scores.

This example has no coefficient quantization, truncation, input representation or RHS discrepancy. Raw scores warn of possible sensitivity, not that error occurs for every input. Canonical profiles are identical for equivalent exact methods by design, while their actual operation sequences need not be. The independent MPFR replay verifies q=4,11,24,53,113.

## 4. Arithmetic-only comparison on existing data

Three source panels are reused separately:

- 37 canonical benign nonbiological application-atlas models, aliases excluded. Observed errors are the existing medians across two flow states and two step lengths at MPFR q=11,24,53.
- Five geometric/continuum mechanisms with the enlarged exact high-order method panel. RMS normalized arithmetic over six states is measured separately at three steps and formats. Full direct-RHS and once-rounded ideal-slope conventions remain separate. At q11, p11/p12 valid pair coverage is .778/.767; no invalid stages are assigned a numerical error.
- Nine benign native IEEE hardware formulations, binary32/64 and four separate/FMA policies. The intended coefficient fixtures match exactly. Increment and stored-state arithmetic are separate, with no unresolved records in these selected native channels.

These are not new application counts. Native and MPFR data share mechanisms, so they are not pooled as independent application samples. Pair comparisons are within order and across distinct construction families, balanced by domain, model, family pair, formula pair, then step. Related Verner labels are combined. Literal duplicate tableaux are not compared as distinct formulas. Named-only subsets exclude extrapolation and internal stress constructions; leave-one-family/domain ranges are also recorded.

Predict the observed error ratio by the score ratio without fitting. Log-ratio skill is one minus weighted squared log prediction error divided by weighted squared observed log ratio. Its baseline predicts equal errors; negative skill is worse than that baseline, not PCA variance explained. Rank gives half credit to overlapping/tied predictor intervals and omits observed ties.

The comparison \(K_0\) is the prior format-specific direct separate-arithmetic small-step RMS proxy, using rounded weights, signed prefix sums, stage-update applicability and once-rounded slope store energy. Contextual energy in the geometric panel adds prior state/Jacobian scale information; native contextual energy is the full operation-tape binade expectation. They are not intrinsic error bounds.

Selected q53 separate-arithmetic skill/rank:

| Panel and scope | Order | Canonical W(1) | Canonical max D₁ | Canonical sum D₁ | K₀ |
|---|---:|---:|---:|---:|---:|
| Atlas, all | 5 | .494/.733 | .393/.726 | .627/.747 | .916/.746 |
| Atlas, named only | 5 | −2.531/.684 | −3.461/.674 | −1.742/.706 | .414/.708 |
| Atlas, named only | 6 | −.999/.484 | −1.149/.484 | −.233/.625 | .396/.746 |
| Geometric, all | 8 | .754/.701 | .843/.756 | .889/.783 | .988/.815 |
| Geometric, external | 10 | −.735/.622 | .408/.747 | .395/.736 | .593/.807 |
| Geometric, internal | 11 | .732/.689 | .784/.689 | .795/.689 | .252/.978 |
| Geometric, all | 12 | .681/.911 | .713/.911 | .765/.911 | .013/.456 |
| Geometric, external only | 12 | −38.966/.822 | −36.143/.822 | −27.889/.822 | .207/.578 |
| Native binary64 | 5 | −6.932/.803 | −9.495/.782 | −5.065/.781 | .835/.830 |
| Native binary64 | 6 | −4.484/.508 | −5.362/.508 | −2.173/.675 | .868/.841 |

The apparent magnitude-skill success of path and derivative scores in the complete p12 panel comes from the exceptionally ill-conditioned internal upper20 witness. Excluding it exposes large overprediction of contrasts among the three external pedigrees. At p11 the magnitude results provide useful warning evidence, but only three distinct internal construction tags are represented, and rank is worse than \(K_0\).

The p5 named atlas negative skill persists across q11/24/53: W scores −2.519, −2.382, −2.531. In the native p5 panel, every leave-family-out W skill lies between −17.84 and −5.00, versus .724–.848 for \(K_0\). Native contextual binade energy gives .918/.837 overall and .812–.926 leave-family-out skill. For stored-state arithmetic, ranks are near chance: native p5 separate binary64 W, max D₁, sum D₁ give .517/.518/.524. The final state update is a distinct channel.

Canonical reduction makes essentially no difference to the ordinary named results. Across all p5 atlas entries, raw W skill is .508 vs canonical .494, raw and canonical sum D₁ .634 and .627. This is expected when redundant extrapolation controls reduce exactly but measured arithmetic still uses their original operation sequences.

**Recommendation.** Retain W and D₁ as mathematically justified potential-sensitivity diagnostics of an exact tableau or its canonical method series. Use W(hL) when the slope-error hypothesis applies, and coefficientwise D₁ bounds when relative perturbation of the scalar stability polynomial is of interest. Neither predicts deterministic arithmetic on arbitrary ODEs, coefficient storage leakage, or exact-arithmetic truncation. No new default score is supported; the D₁ calculation does not consistently improve on W or simpler arithmetic diagnostics.

## Replay

Run bash reproduce.sh /path/to/RKResearch/ai-generated/research. Requires Python 3, gmpy2, python-flint and the pinned sibling research inputs. No new RHS solve or hardware execution. The independent verify.py enumerates paths on rational fixtures, checks merging, dead pruning, cloning invariance and the arithmetic counterexample. prepare.py computes raw/canonical profiles and rounded-weight scores; compare.py uses existing arithmetic-only channels; summarize.py records reduction counts and within-order score-rank agreement. Regenerated outputs are checked against REPRODUCE.sha256. These are exact mathematical and rigorous interval checks, not Lean-native proofs.
