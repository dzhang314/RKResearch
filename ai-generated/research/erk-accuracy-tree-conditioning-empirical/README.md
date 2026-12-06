# Full-tree relative coefficient sensitivity: realized leakage and arithmetic

The canonical full-tree condition number \(\mathcal C_p\) measures worst-case relative perturbations of the order conditions, not truncation error. It is a useful mathematical diagnostic. Here we independently compute it on the existing exact tableau catalog, and distinguish three different empirical targets:

1. The largest actual factorial-relative order-condition perturbation caused by rounding the tableau to a specified precision.
2. The resulting coefficient-storage error in an actual ODE step.
3. Arithmetic error in executing the already stored tableau.

The first target is well predicted by \(\mathcal C_p\) in much of the catalog. The latter two are not. No new default accuracy score is recommended.

The entire study uses 67 literal exact tableau representations, plus the alias QD4 = classical RK4. All 434,106 tested finite-perturbation inequalities are certified, without interval overlap. No ODE simulations or application-census entries are added.

## 1. Definitions and efficient exact differentiation

Write \(w_t=\mathbf b^T\boldsymbol\Phi_t(A)\). Independently multiply each coefficient \(e\) of \(A,\mathbf b\) by \(1+u_e\). Define

\[
 d_t\coloneqq\sum_e\left|[u_e]\,t!w_t(\mathbf u)\right|,
 \qquad
 G_n\coloneqq\max_{|t|=n}d_t,
 \qquad
 \mathcal C_p\coloneqq\max(1,G_1,\ldots,G_p).
 \tag{1}
\]

The [full-tree sensitivity theorem](../erk-full-tree-relative-conditioning/README.md) proves canonical minimum-realization property, coefficientwise perturbation bounds, and a restricted spine lower estimate. Its spine families are formed by unary extensions and adding leaf children in the two stated configurations; we use exactly those families, not a fitted sample of trees. For each grade, replace the maximum in \(G_n\) by the maximum over its spine trees to obtain the restricted estimate. The full order-p condition number and the order-\(p+1\) value (which includes sensitivity of principal-error coefficients) are computed separately.

For computational efficiency, we independently implement shared-subtree reverse differentiation, rather than repeatedly expanding all occurrences as separate trees. For a fixed top tree \(t\), calculate the weight vector \(\boldsymbol\Phi_v(A)\) and its extension \(A\boldsymbol\Phi_v(A)\) for each distinct subtree \(v\). Initialize the adjoint of \(\boldsymbol\Phi_t(A)\) to \(\mathbf b\). Traverse distinct subtrees in decreasing order. For a child \(v\) of \(u\) with multiplicity \(m\), its extension adjoint is the current adjoint of \(\boldsymbol\Phi_u(A)\), multiplied coordinatewise by the product of all other child extension vectors and by \(m\). If that extension adjoint is \(\boldsymbol\mu\), add

\[
 A^T\boldsymbol\mu
 \quad\text{to the adjoint of }\boldsymbol\Phi_v(A),
 \qquad
 \boldsymbol\mu\boldsymbol\Phi_v(A)^T
 \quad\text{to the derivative with respect to }A.
\]

The derivative with respect to \(\mathbf b\) is \(\boldsymbol\Phi_t(A)\). This is just reverse differentiation of the extension and rooted-sum recursions. All occurrences of a shared coefficient are summed **with sign before taking absolute values**. The ordinary derivative component is multiplied by its corresponding tableau coefficient to obtain the relative derivative in (1).

Every weight and relative derivative is homogeneous of degree \(|t|\) in the tableau coefficients. Therefore for rational tableaux the complete calculation uses integer coefficients after scaling by a common denominator, and divides the result by that denominator to power \(|t|\). For exact algebraic and isolated-root tableaux we use certified Arb coefficient enclosures, polynomial multiplication, and rigorous interval propagation. The underlying ordinary order certificates remain those of the previous exact tableau research. An interval containing zero is not a new proof of a vanishing order condition.

Independent symbolic differentiation of all 17 trees through order five verifies the complete signed derivatives on a signed rational tableau. The chain derivative norms of every catalog tableau also agree exactly or in rigorous intervals with the independently calculated \(D_{1,\ell}\) stability sensitivities from the [preceding conditioning study](../erk-accuracy-canonical-conditioning-empirical/README.md). Summing the signed relative derivatives gives \(|t|w_t\), another exact homogeneity check.

The canonical quotient is independently checked from the same exact coefficient data. Only eight entries have merged stages; all such entries are rational and receive an independent canonical derivative calculation. Output-dead pruning alone leaves every relative tree-perturbation polynomial unchanged, as proved in the companion theorem, so those cases need no duplicate full computation. In this catalog the raw and canonical maxima \(\mathcal C_p\) are identical, though individual tree norms can decrease under merging. This is a sample observation, not a general equality theorem.

## 2. Rigorous finite coefficient perturbation bound

Let \(n=|t|\), with coefficient relative perturbations \(|u_e|\le\eta\). The signed weight is a homogeneous degree-\(n\) polynomial: each tree stage assignment uses one output coefficient and \(n-1\) edge coefficients. Define its absolute mass

\[
 a_t\coloneqq t!\,|\mathbf b|^T\boldsymbol\Phi_t(|A|).
 \tag{2}
\]

Expanding each product of \(n\) factors \(1+u_e\), its degree-\(k\) terms have at most \(\binom nk\) choices by occurrence, including repeated coefficient indices. Taking the triangle inequality for terms of degree at least two gives

\[
 \left|t!\bigl(w_t(\mathbf u)-w_t(0)\bigr)\right|
 \le \eta d_t+
     \bigl((1+\eta)^n-1-n\eta\bigr)a_t .
 \tag{3}
\]

The first-order term retains signed cancellation among occurrences of each parameter. The absolute remainder is essential; this is not a claim that the first-order condition number alone bounds a finite perturbation.

For binary MPFR significand precision \(r\) with unbounded normal exponent range, exact round-to-nearest coefficients satisfy the componentwise relative bound \(\eta=2^{-r}\) (exact zero stays zero). For an exact order-p method, define the realized normalized coefficient leakage at grade \(n\le p\) by

\[
 L_{n,r}\coloneqq
 2^r\max_{|t|=n}|t!\widehat w_t-1|,
 \qquad
 L_{\le p,r}\coloneqq\max_{1\le n\le p}L_{n,r}.
 \tag{4}
\]

Here \(\widehat w_t\) uses the actual rounded coefficients. For grade \(p+1\) we instead compare \(t!(\widehat w_t-w_t)\), not the already nonzero principal residual against zero.

We compute these quantities at \(r=11,24,53\) using exact dyadic arithmetic, and rigorous interval arithmetic only where the isolated-root tableau's rounded coefficient is not uniquely determined by the existing enclosure. In particular the tiny unresolved tap in the project ERK11 minimum17 is retained as a rounding interval; it is not asserted zero. The earlier direct-arithmetic zero-surrogate margin proof has a separate scope.

Across the 67 literal representations there are 56,425 ordinary condition rows checked against their known order values in exact rational or interval arithmetic, and 144,702 tree rows through grade \(p+1\). Inequality (3) is verified at three formats for every such row: **434,106 checks, each exact or with its upper actual error bound no greater than its lower finite-perturbation bound. No unresolved interval overlaps.**

Two severe cases show why the nonlinear remainder cannot be discarded:

| Tableau and r11 result | \(L_{\le p,11}/\mathcal C_p\) | Largest per-tree realized normalized leakage / first variation, through p+1 |
|---|---:|---:|
| Project ERK11 weighted23 | 4,852 | \(7.8715\times10^{13}\) (grade 12) |
| Project ERK12 upper20 | \(3.9847\times10^7\) | \(4.0824\times10^{13}\) (grade 13) |
| Project ERK11 minimum17 | .0959 | 4.1514 (grade 12) |

All obey (3). At r53 the corresponding lower-grade maximum-to-condition-number ratios are about .00464, .00258 and .0591. A poorly conditioned exact order certificate can be extremely sensitive to small but finite coefficient changes, and first-order sensitivity is not by itself a finite-precision guarantee.

## 3. Full-tree and spine results

The complete calibrated panel uses the same frozen exact sources as the scalar and canonical path studies: published exact rational or radical methods, specifically labeled nearby reconstructions, existing internal stress and minimum-stage witnesses, and extrapolation controls. No closely related methods are treated as statistically independent pedigrees. QD4 and RK4 have identical literal coefficients.

Selected full and spine scores:

| Tableau | Full Cₚ | Spine Cₚ | Scalar W(1) |
|---|---:|---:|---:|
| Classical RK4 | 4 | 4 | 1.70833 |
| 3/8 RK4 | 8.33333 | 8.33333 | 2.375 |
| Butcher5 | 13.9167 | 13.9167 | 2.63828 |
| He–Huang QD10 | 69.9205 | 62.3671 | 6.33906 |
| He–Huang QD12 | 127.99994 | 99.8479 | 7.46684 |
| Feagin12-nearby | 21,698.8 | 21,698.8 | 30.1577 |
| Ono12 | 196,774.7 | 196,774.7 | 243.165 |
| Project ERK11 minimum17 | 1,709,845 | 1,581,535 | 6242.484 |
| Project ERK11 offmesh20 | 874,977,816 | 27,834,009 | 5695.946 |
| Project ERK11 signed25 | 1,379,087 | 143,141 | 892.816 |
| Project ERK11 weighted23 | \(3.10023\times10^{15}\) | \(2.87921\times10^{10}\) | 22,265,132 |
| Project ERK12 upper20 | \(2.20576\times10^{12}\) | \(4.55986\times10^{10}\) | 1,193,806 |

The companion theorem gives a separate mathematical example of nonlinear sensitivity invisible to scalar stability perturbations. These actual exact high-order tableaux reinforce the difference: even the stability-perturbation aggregate need not capture the maximal nonlinear order-condition gradient.

The restricted spine maximum has identical reported enclosures to the full maximum in 51 of 67 literal representations, and is rigorously strictly smaller in the other sixteen. Equality of two non-singleton enclosures alone is not an exact equality proof. The median spine/full ratio is one through orders 5–10 in this sample. It falls to .0678 in the four internal p11 entries. Worst individual ratios are \(9.2871\times10^{-6}\) for weighted23, .02067 for upper20, .03181 for offmesh20 and .10379 for signed25. Thus the inexpensive spine calculation is a useful lower screening bound, not a substitute for the full condition number.

## 4. Predicting realized order-condition leakage

This is the directly relevant target for \(\mathcal C_p\), rather than actual numerical step errors. For each same-order distinct-construction-family pair, compare the true \(L_{\le p,r}\) ratio from (4) to the predictor ratio without fitting. Distinct formulas within each family pair are averaged first. Literal coefficient duplicates are consolidated and related Verner family labels combined. Log-ratio skill is one minus squared log prediction error divided by squared observed log ratio, with the equal-error prediction as baseline. Rank gives tied/overlapping predictor intervals half credit; actual ties are omitted. Positive-log and rank coverage are reported separately, so an exactly zero realized leakage is not replaced by an arbitrary positive floor.

Selected r53 skill/rank:

| Order | Full Cₚ | Spine Cₚ | W(1) | Max D₁ |
|---:|---:|---:|---:|---:|
| 5 | .744/.891 | .741/.891 | .711/.845 | .689/.836 |
| 6 | .971/.827 | .971/.827 | .940/.814 | .949/.814 |
| 7 | .955/.905 | .954/.905 | .923/.810 | .937/.857 |
| 8 | .906/.958 | .899/.958 | .856/.931 | .644/.861 |
| 10 | .851/.967 | .836/.967 | −.053/.600 | −.295/.600 |
| 11 | .966/1 | .771/1 | .591/.667 | .500/.667 |
| 12 | .944/1 | .996/1 | .870/1 | .860/1 |

At p10, removing any single family leaves full-\(\mathcal C_p\) skill .765–.929 and rank .950–1. The p12 named external subset gives .980/1, but comprises only three pedigrees. The full profile gives meaningful empirical prediction of how badly the stored tableau violates its high-order algebraic equations. In particular it improves strongly on scalar path/stability measures at p10. It is not a prediction of absolute error: even at r53 the median \(L_{\le p,53}/\mathcal C_p\) is only about .10–.16 for p5–10. The entire grade-specific comparison, named-only subsets, format variation and family holdouts are preserved.

## 5. Actual ODE coefficient and arithmetic errors

The previous MPFR and IEEE tests give a different target: local increment error due to actual rounded coefficients. We reuse the earlier 37 nonbiological canonical atlas formulations, five geometric/continuum mechanisms, and nine native IEEE models. These are existing source panels and are kept separate, with no new ODE counts. For the geometric panel, each of the six states and three step lengths is matched before nested family/domain averaging. Native binary32/64 coefficient storage channels are distinct from the separately executed arithmetic and FMA policies. Invalid stage results are not assigned finite errors.

The grade-one realized descriptor is precisely the format-dependent normalized residual \(2^r|\widehat{\mathbf b}^T\mathbf1-1|\); it is allowed to be zero. The leading-grade ranking compares first the exact first nonzero conventional leakage grade (lower grade predicts larger small-step error), then its magnitude. It has no log-ratio magnitude prediction across different grades. The contextual signed-leakage-through-three predictor uses the existing signed rooted-tree contractions on each actual problem, state, step and format.

Selected r53 actual **coefficient-storage increment** skill/rank:

| Panel/order | Full Cₚ | Realized all-grade max | Realized grade 1 | Leading grade+size (rank only) | Signed through 3 |
|---|---:|---:|---:|---:|---:|
| Atlas p5 | −.019/.561 | −.088/.541 | .965/.887 | .892 | — |
| Atlas p5 named | −.696/.608 | −1.153/.534 | .695/.838 | .845 | — |
| Geometric p5 | .010/.581 | −.081/.551 | .984/.897 | .901 | .999999876/1 |
| Geometric p8 | .549/.617 | .522/.655 | 1.000/.936 | .936 | .999999984/1 |
| Geometric p10 | −9.390/.279 | −9.183/.246 | .993/.900 | .900 | .999999798/1 |
| Geometric p11 | −4.534/.474 | −3.635/.474 | .238/.807 | .807 | .999999752/1 |
| Geometric p12 | −7.983/.778 | −4.258/.778 | .521/.806 | .889 | .999998916/1 |
| Native p5 binary64 | −.077/.563 | −.258/.490 | .824/.845 | .852 | — |
| Native p6 binary64 | −.271/.333 | −.293/.500 | .999/1 | 1 | — |

Grade-one positive-log coverage is incomplete where that residual vanishes: .736 for geometric p5, 1 for p10/p11, and only .167 for p12. Leading-grade rankings include zero-residual comparisons without introducing a logarithmic floor. The contextual signed-through-three comparisons have full positive-log and valid coverage at these geometric r53 orders. These results are strong evidence for the earlier low-grade signed leakage hierarchy, not for a new general intrinsic predictor.

For actual **arithmetic increment** error the condition number does worse. Native p5 separate binary64 gives full \(\mathcal C_p\) −16.729/.740 vs the earlier rounded-weight small-step \(K_0\) .835/.830. Geometric p10 gives −16.999/.473 vs .593/.807. Geometric p11 gives −4.346/.356 vs .252/.978. All-format and source-family exclusions, with native FMA-sum and separate stored-state checks, are in the result archive. This is consistent with the condition-number hypothesis: it concerns perturbations of coefficient equations, not arbitrary primitive-operation rounding.

**Recommendation.** \(\mathcal C_p\) is a genuine canonical worst-case order-condition robustness descriptor, distinct from scalar stability sensitivity, and particularly informative for extreme near-minimal-stage methods. Its natural finite-perturbation interpretation requires the higher-degree term (3). The spine value is an inexpensive lower bound when a full tree calculation is prohibitive. Neither replaces the actual precision-specific first nonzero signed leakage profile for coefficient storage, nor the explicit arithmetic model for numerical execution. No new default empirical error column is warranted.

## Reproducibility

Run bash reproduce.sh /path/to/RKResearch/ai-generated/research. An optional second argument points to the isolated canonical W/D empirical packet if it has not yet been integrated. The scripts use gmpy2, python-flint, SymPy (independent symbolic audit), the pinned exact tableau fixtures, and the existing compressed observations. The full preparation is resumable by literal method; temporary per-method caches are not included in this packet. The replay checks SHA-256 of every generated file. These are mathematical proofs, exact rational and rigorous interval checks, not Lean-native verification or new ordinary order certificates.
