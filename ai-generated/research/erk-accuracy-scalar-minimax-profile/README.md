# Sharp scalar autonomous principal error: exact compression and a cautionary optimizer

This study provides a very inexpensive intrinsic diagnostic for scalar autonomous RK accuracy, and a reason **not** to add it to the default all-problem scorecard.

- The signed conventional principal coefficients collapse into integer-partition classes. A sign-consistency calculation over \(\mathbb F_2\) decides whether their grouped absolute sum is the sharp scalar constant.
- A Walsh transform and one elementary inequality give a certified bracket without optimization. A small interval Bernstein calculation resolves all 68 tested formula entries (67 literal coefficient representations) to relative interval width below \(10^{-7}\); these are not 68 independent constructions.
- The sharp scalar constant has an **unattained infimum** \(1/120\) over real four-stage order-four ERK tableaux. Every near-minimizer has coefficient size growing reciprocally in its objective gap. The sharp asymptotic product is \(11/8640\), and its full vector-valued Euclidean principal-error limit is \(1/30\). See [the exact proof](RK4-INFIMUM.md).
- On the existing benign ODE panels, optimizing the scalar test class does not give a generally better empirical predictor, even on three scalar benchmark problems. No extra default score is warranted.

No new ordinary stage-count bound, numerical trajectory workload or application inventory increment is claimed.

## 1. The scalar autonomous quantity

For a rooted tree \(t\) of grade \(n=p+1\), the conventional principal-error coefficient is

\[
 e_t\coloneqq
 \frac{\mathbf b^T\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)}. \tag{1}
\]

Let \(m_j(t)\) count its vertices of outdegree \(j\). At a point of a scalar autonomous vector field, with \(a_j=f^{(j)}(0)\), the elementary differential is \(\prod_j a_j^{m_j(t)}\). The nonleaf outdegrees form a partition \(\lambda\) of \(p\). With \(m_j(\lambda)\) its multiplicities, combine signed coefficients as follows:

\[
 g_\lambda\coloneqq\sum_{\substack{|t|=p+1\\
                   m_j(t)=m_j(\lambda)\ (j\ge1)}}e_t,
 \qquad
 P(a_1,\ldots,a_p)\coloneqq
 \sum_{\lambda\vdash p}g_\lambda\prod_{j=1}^p a_j^{m_j(\lambda)}.
 \tag{2}
\]

The full scalar expression with variable \(a_0\) is
\(a_0P(a_1,a_0a_2,\ldots,a_0^{p-1}a_p)\), because
\(m_0=1+\sum_{j\ge1}(j-1)m_j\). Thus imposing
\(|a_0|\le1,\ldots,|a_p|\le1\) leads to exactly the same maximum as setting \(a_0=1\). Every such finite scalar jet is realized by its Taylor polynomial. The sharp scalar constant and two cheaper quantities are

\[
 \begin{aligned}
 \mathcal E^{\rm sc}_{p+1}
   &\coloneqq \max_{|a_j|\le1}|P(a_1,\ldots,a_p)|,\\
 L_{\rm sc}&\coloneqq\sum_{\lambda\vdash p}|g_\lambda|,\\
 V_{\rm sc}&\coloneqq\max_{\varepsilon_j\in\{-1,1\}}
             |P(\varepsilon_1,\ldots,\varepsilon_p)|.
 \end{aligned} \tag{3}
\]

These are specific to **scalar autonomous** vector fields with unit derivative bounds. They are not scalar nonautonomous error norms, full Euclidean vector-field norms, or finite-step stability measures. Every partition occurs: start with a leaf and repeatedly expand a leaf into a vertex with the prescribed number of children. Consequently the scalar seminorm on principal coefficient vectors has a kernel of dimension \(T_{p+1}-\pi(p)\), where \(T_n\) counts rooted trees and \(\pi\) integer partitions. Distinct monomials are linearly independent on the interior of the cube.

The exact relationship to the full sharp Euclidean constant is

\[
 V_{\rm sc}\le\mathcal E^{\rm sc}_{p+1}
 \le\frac{L_{\rm sc}+V_{\rm sc}}2
 \le L_{\rm sc}\le\|\mathbf e\|_1,\qquad
 \mathcal E^{\rm sc}_{p+1}\le\mathcal E_{p+1}.
 \tag{4}
\]

To prove the middle bound, fix the signs of the derivative values and write their magnitudes in \([0,1]\). The positive terms have sum at most their positive vertex coefficient mass, and the negative terms have absolute sum at most their negative vertex coefficient mass. The larger of these two masses is \((L_{\rm sc}+|P(\varepsilon)|)/2\). Maximizing proves (4). A derivative that vanishes can be given either sign. The bound is sharp, for example \(P=a_1^4-a_2^2\) gives \(V_{\rm sc}=0,L_{\rm sc}=2,\mathcal E^{\rm sc}_5=1\).

Equality \(\mathcal E^{\rm sc}_{p+1}=L_{\rm sc}\) holds **if and only if** signs \(\varepsilon_j\) can align every nonzero term to one common sign. Necessity follows from equality in both triangle inequalities: every variable appearing in a nonzero term must have absolute value one, and all the terms must have the same sign. Sufficiency follows by evaluating at that vertex. Writing derivative signs and the common sign as bits gives a linear consistency problem over \(\mathbb F_2\). An inconsistent row combination is a witness of strict inequality. Moreover the vertex values are the Walsh transform of coefficients grouped by their parity classes, computed with \(O(p2^p)\) additions.

Changing signs of all odd-indexed derivatives multiplies \(P\) by \((-1)^p\). Hence \(a_1\) may be restricted to \([0,1]\), and its positive sign suffices in the vertex calculation.

## 2. Efficient computation and certified global bounds

The grouped coefficients need not be found by enumerating all rooted trees. Set the formal Taylor polynomial of the scalar vector field to

\[
 f(z)\coloneqq1+\sum_{k=1}^{p}\frac{a_k}{k!}z^k. \tag{5}
\]

Starting from zero, form each RK stage and the output as ordinary formal power series in \(h\) truncated through degree \(p+1\). Independently insert \(Y(h)=\sum_{d\ge1}Y_dh^d\) into \(Y'=f(Y)\). Each polynomial coefficient \(Y_d\) or output coefficient has weighted derivative degree \(d-1\), so the monomials are indexed by at most \(\pi(d-1)\) partitions. Their difference at degree \(p+1\) is exactly (2). This works for any coefficient algebra in which the required rational scalars exist. For algebraic tableaux, common-denominator scaling of \(h\) together with use of \(a_k/k!\) as formal variables makes the direct stage recurrence integral. The source code implements this exact calculation.

The remaining optimization is also small. If \(j>p/2\), no monomial contains \(a_j\) more than once, or contains it with another such high derivative. Writing \(P=P_0+\sum_{j>p/2}a_jP_j\), with coefficients depending only on lower derivatives, eliminates those variables exactly. The objective is \(|P_0|+\sum_{j>p/2}|P_j|\) on a box of just \(\lfloor p/2\rfloor\) variables.

Represent the vector of these polynomials in a common tensor-product Bernstein basis on a box. Nonnegativity and partition of unity of that basis imply that the largest \(\ell^1\) norm of its Bernstein coefficient vectors is an upper bound for the objective. Evaluating corners gives feasible lower bounds. Subdivision by the de Casteljau rule gives new boxes and their upper bounds. Pruned boxes retain their upper bounds; the final upper endpoint bounds the entire original box, not just selected local optima.

All starting coefficients are exact rationals or certified Arb intervals. The Bernstein calculations use IEEE binary64 intervals: input rational endpoints are checked against their binary conversions, and each addition and multiplication is enclosed by outward adjacent-float rounding. The independent low-point witness is reevaluated with Arb. The midpoint split is checked to be exact. Thus the reported endpoints are rigorous under the standard binary64 correctly rounded arithmetic model. The tolerance only determines when to stop subdividing; it does not change the definition of the maximum. An independent exact rational calculation of the Bernstein coefficients and both halves of each axis in a test problem checks the interval implementation.

## 3. Tested tableaux and results

The frozen panel contains the 26 rational p5–8 records, the separately verified historical and high-order external tableaux, the He–Huang QD family, the new exact nearby reconstructions where explicitly labeled, and the project's exact ERK11 minimum-stage/ERK12 upper-stage witnesses and their existing order-eleven comparators. Five simple rational reference entries are also included. We do not treat embedded outputs, extrapolation variants, and literal duplicate formulas as independent method pedigrees. In particular He–Huang QD4 is precisely classical RK4; both source entries are retained but their literal coefficient representation is identified.

All 68 source formula entries (67 literal coefficient representations) have independently checked scalar coefficients: 34 exact rational formal-series/all-tree checks, 20 exact two-way integral algebra checks, eight exact integral algebra formal-series checks with independent all-tree interval replay, four independent dual interval computations for very large denominator exact nearby/other algebraic reconstructions, and two for the existing certified isolated-root tableaux. For the latter groups, an interval containing zero is not an assertion of new exact ordinary order; the earlier exact order certificates remain the prerequisite.

All 68 global minimax intervals resolve within relative width \(10^{-7}\); at most 90 box splits per entry were required. Eleven entries satisfy exact sign alignment and 57 have incompatible sign constraints. Eleven entries have a feasible nonvertex point exceeding every vertex by more than one part per million, including Higham–Hall order five by 35.8%. Optimizing only over derivative-sign vertices is therefore not generally exact.

The following are medians of \(\mathcal E^{\rm sc}_{p+1}/\|\mathbf e\|_1\) in this fixed panel (literal duplicates consolidated). They describe the sampled formula representations, **not a statistical law in the order**.

| Order | Rooted trees at grade \(p+1\) | Scalar partitions | Median scalar/full coefficient sum |
|---:|---:|---:|---:|
| 4 | 9 | 5 | .739 |
| 5 | 20 | 7 | .635 |
| 6 | 48 | 11 | .361 |
| 7 | 115 | 15 | .228 |
| 8 | 286 | 22 | .131 |
| 9 | 719 | 30 | .0715 |
| 10 | 1842 | 42 | .0716 |
| 11 | 4766 | 56 | .0527 |
| 12 | 12486 | 77 | .0997 |

For example the scalar constant of Stepanov10 is only about 2.17% of its full conventional coefficient sum. Classical RK4 has exact scalar constant \(23/960\), attained by sign alignment. The 3/8 rule has scalar constant approximately .0216049383; the four-stage infimum is substantially smaller but unattainable. These ratios quantify the potential loss of information from scalar-only test classes and signed isomeric cancellation; they do not measure actual errors on vector ODEs.

## 4. Existing ODE evidence without additional numerical solves

We reuse two existing panels, separately: 37 canonical nonbiological benign application-atlas models (domain-balanced; aliases excluded) and five geometric/continuum ODEs with the enlarged exact high-order method panel. Each same-order distinct-construction-family comparison is normalized by its method-pair error ratio. Repeated flow states and step sizes are averaged within each formula pair, then formula pairs within family pairs, followed by equal model and domain weighting. The Verner family labels from different sources are conservatively combined. No extra cases are counted in the application inventory. The no-fit log-ratio skill is \(1-\operatorname{mean}((\log_2 r_{\rm obs}-\log_2r_{\rm pred})^2)/\operatorname{mean}((\log_2r_{\rm obs})^2)\), using the same nested weights. Its baseline is predicting equal error, not a fitted regression; it is not claimed to be the variance explained by a PCA direction. Rank concordance ignores actual ties and gives overlapping predictor intervals half credit.

Selected results, showing skill/rank:

| Panel | Order | Scalar minimax | Conventional L1 | Relative L∞ |
|---|---:|---:|---:|---:|
| Atlas | 5 | .758/.894 | .752/.867 | .875/.918 |
| Atlas | 6 | .600/.795 | .454/.617 | .706/.835 |
| Geometric/continuum | 5 | .765/.935 | .784/.898 | .963/.987 |
| Geometric/continuum | 8 | .400/.734 | .369/.717 | .693/.832 |
| Geometric/continuum | 10 | .415/.796 | .763/.856 | .617/.779 |
| Geometric/continuum | 11 | .745/.837 | .761/.930 | .750/.930 |
| Geometric/continuum | 12 | .376/.709 | .582/.709 | .548/.813 |

The high-order panels contain only a few genuinely independent pedigrees. The full leave-one-pedigree ranges and alternate grouped L1/vertex results are in `score-comparison.json`. These values do not establish a universally best scalar score, and in particular provide no evidence that the additional scalar optimization improves the default vector accuracy scorecard.

One independent exact replay also checks all 78 combinations of the 26 p5–8 rational methods with the three autonomous scalar A1, A2, A4 cases from the historical DETEST suite. Evaluating the grouped principal polynomial at their actual scalar derivative values agrees **exactly** with the direct rational RK-vs-flow Taylor coefficients. This verifies the intended mathematical meaning of the scalar profile. It does not claim broad empirical superiority of its unit-derivative worst case: the p5 scalar minimax gives skill .739/rank .930 on these three cases, versus .825/.973 for relative L∞. The scalar identity is exact, but a uniform unit-jet class is not an empirical distribution of real scalar IVPs.

## Reproduction

Run

```sh
bash reproduce.sh /path/to/RKResearch/ai-generated/research
```

Requires Python 3, gmpy2, python-flint, NumPy, SciPy and SymPy, using the sibling exact tableaux and observations whose hashes are recorded in `scalar-input-hashes.json` and `score-comparison.json`. There are no network lookups or external ODE solves. Development may additionally provide `--lane` to the preparation/comparison scripts for their isolated staging copies before all sibling packets have been integrated.

The full mathematical proof of the sharp four-stage obstruction appears in [RK4-INFIMUM.md](RK4-INFIMUM.md), with exact symbolic replay in `rk4_scalar_infimum.py`. The scalar grouping and Euclidean comparison use the previous [sharp signed Euclidean result](../erk-accuracy-euclidean-minimax/README.md). The scalar-autonomous classes are coarser than the scalar-nonautonomous isomeric classes studied by Butcher and Podhaisky, [*Isomeric trees and the order of Runge–Kutta methods*](https://doi.org/10.1016/j.cam.2022.114480). The four-stage theorem was independently audited by a separate research worker; no Lean-native certificate is claimed for these theorems.
