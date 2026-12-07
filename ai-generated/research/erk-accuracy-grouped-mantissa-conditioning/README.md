# Correlated mantissa rounding: conditioning versus actual leakage

## Result and scope

Grouping exactly correlated coefficient-conversion errors sharpens a rigorous first-order bound, but does **not** warrant adding another default empirical accuracy score. The improvement in predicting the largest residual among *all* paid order conditions is small. Its improvement in predicting the first failed grade is format-dependent. For actual coefficient-conversion error on held-out problem/constructor blocks, neither grouped norm is competitive with computing the realized, precision-specific order-condition residuals.

This is a read-only reanalysis of the frozen exact-tableau inventory in [memory/electrodiffusion](../erk-accuracy-memory-electrodiffusion-holdout), using the independently reconstructed rational/algebraic coefficients, [full-tree differentiation](../erk-accuracy-tree-conditioning-empirical) and [scorecard revalidation](../erk-accuracy-scorecard-revalidation). It introduces no fresh ODE solves, method or ODE-mechanism counts, or changes to the scorecard. See [DESIGN.md](DESIGN.md) for the frozen comparison, including its secondary local-error analysis.

## 1. Definitions

Write the nonzero real tableau coefficients as \(x_i=s_i2^{e_i}m_i\), where \(s_i\in\{-1,1\}\) and \(1\leq m_i<2\). Here \(x_i\) ranges over entries of \(A\) and \(\mathbf b\). A zero coefficient is unchanged by conversion. At binary precision \(q\), put \(u=2^{-q}\) and \(\Delta=2u\). We consider round-to-nearest, ties-to-even, with unbounded exponent range, as in the original coefficient archive. The normalized mantissa perturbation is
\[
\theta_i \coloneqq \frac{\operatorname{RN}_q(m_i)-m_i}{u},\qquad |\theta_i|\leq 1.
\tag{1}
\]
There is no stage evaluation or arithmetic-roundoff model in (1).

Partition the nonzero, nonrepresentable mantissas into classes modulo \(\Delta\) and reflection. For nonties, \(m_i=\eta_i m_j+k\Delta\), with \(\eta_i=\pm1\) and integer \(k\), implies \(\theta_i=\eta_i\theta_j\). Half-grid ties have magnitude one; their signs are determined by parity. Thus each class has a representative \(j\), with an exactly known orientation \(\eta_i\) relative to it. Exactly representable entries are excluded. Eventual grouping uses the same equivalence modulo dyadic rational numbers, with a certified sufficiently large precision.

For a tree \(t\) let \(n=|t|\) and define the relative residual and its relative coefficient derivatives by
\[
\begin{aligned}
r_t &\coloneqq t!\,\mathbf b^{\mathsf T}\!\mathbf\Phi_t(A)-1,\\
H_i(t)&\coloneqq x_i\frac{\partial r_t}{\partial x_i}.
\end{aligned}
\tag{2}
\]
For a paid tree the initial residual is zero. If \(\mathcal C_q\) is the class partition, the response to a unit normalized mantissa perturbation of each representative is
\[
g_C(t)\coloneqq\sum_{i\in C}\frac{\eta_i H_i(t)}{m_i}.
\tag{3}
\]
We compare ordinary norms of \(H_i(t)\) (R1, R2), independent binade norms of \(H_i(t)/m_i\) (B1, B2), the latter restricted to nonrepresentable entries (active1, active2), and the norms of the grouped responses (group1, group2). The groups are calculated separately at each precision. An actual-phase diagnostic is the absolute value of \(\sum_C \theta_{j(C)}g_C(t)\), using the known converted coefficients.

The following rigorous bound applies to exact order conditions and coefficient conversion, without independence assumptions:
\[
\left|\frac{\widehat r_t}{u}-\sum_C\theta_{j(C)}g_C(t)\right|
\leq t!\,|\mathbf b|^{\mathsf T}\!\mathbf\Phi_t(|A|)
       \frac{(1+u)^n-1-nu}{u}.
\tag{4}
\]
Indeed the elementary weight is homogeneous of total degree \(n\) in the tableau entries, and replacing every monomial by its absolute value bounds the terms of perturbation degree at least two. Each relative perturbation has magnitude at most \(u\). In particular
\[
\left|\sum_C\theta_{j(C)}g_C(t)\right|
\leq \sum_C |g_C(t)|
\leq \sum_{\theta_i\ne0} |H_i(t)/m_i|
\leq \sum_i |H_i(t)|.
\tag{5}
\]
The grouped \(\ell^1\) response gives a smaller worst-case bound on the first derivative. The grouped \(\ell^2\) response is instead a hypothetical equal-variance independent-class noise metric; coherent signed contributions may *increase* it relative to the active independent-coordinate norm. Different classes need not have independent deterministic rounding phases. Arbitrary redundant representations of the same B-series also need not share these conversion errors. These are diagnostics for the literal tableau and format, not representation-independent error invariants.

All class relations in the replay are exact expressions in the existing rational/radical/cubic algebra. We merge algebraic entries only when their signed nonconstant coordinates cancel identically, with the remaining rational coordinates having the required lattice relation. We do not assume the converse in an algebra with possible additional relations. Thus algebraic grouping is conservative. In particular, interval overlap does not justify a merge. The actual precision-specific signed mantissa relations are checked exactly against independently rounded coefficients; rational class completeness is also checked against unequal representative error magnitudes. The algebraic derivatives and absolute-mass bounds are enclosed with outward Arb arithmetic.

### A nonzero residual invisible to the grouped first derivative

The classical \(3/8\) rule gives a small exact example. Its only nondyadic coefficients are \(a_{21}=1/3\) and \(a_{31}=-1/3\). If \(x=\operatorname{RN}_q(1/3)=1/3\pm u/6\), then the rounded abscissae are \((0,x,1-x,1)^{\mathsf T}\), and \(\mathbf b\) is unchanged. For the extension of the tree with two leaves (order four, factorial twelve),
\[
12\,\mathbf b^{\mathsf T}\!A\mathbf c^{\odot2}-1
=\frac{12}{8}(3x^2-2x+1)-1
=\frac92(x-1/3)^2=\frac{u^2}{8}.
\]
The first derivative within the single correlated mantissa class vanishes identically, but the relative order residual is nonzero at every precision. The exact replay records \(|\widehat r_t|/u=u/8\) in this row. Even perfect knowledge of the first-order class correlations cannot replace actual higher-order coefficient leakage.

## 2. Complete paid-tree study

There are 52 literal method entries, of which He--Huang QD4 is exactly classical RK4. Removing this alias leaves 51 distinct tableaux (30 rational and 21 algebraic; orders 4--12). For each, every paid rooted tree through order \(p\) is used, at \(q=11,24,53,113\).

The exact replay has 35,738 method-tree rows and 142,952 method-tree-format rows. It verifies:
- 18,576 stored coefficient slots (including zeros) against independent nearest-even conversion;
- 13,188 exact finite-precision class identities and zero exclusions, plus 13,160 eventual-class identities on eligible formats;
- all 142,952 bounds on the phase response and the grouped bound on \(|\widehat r_t|/u\);
- 142,868 outward-certified higher-order remainder inequalities and 84 interval overlaps, and 126,248 outward-certified grouped-versus-active inequalities with the remaining interval overlaps. The latter inequalities follow mathematically from (4)--(5); overlap is not used as an additional numerical proof.

At \(q=24,53,113\), 122 nonzero coefficients are exactly representable and 2,995 remain active. Of these active entries, 628 are merged, leaving 2,367 classes. At \(q=11\) the counts are 121, 2,996, 627 and 2,369, respectively. No half-grid ties occur in this panel. Eventual groups agree with finite groups on all eligible formats: 50 tableaux at \(q=11\), all 51 at the other precisions. The one conservative threshold above eleven is fourteen (Tsitouras--Papakostas6).

For the cumulative paid-tree maximum, the ratio of group1 to ordinary R1 (over the 51 tableaux) has minimum 0.0900, median 0.6431 and maximum 0.8765. Relative to **active** binade L1 the same statistics are 0.4670, 0.9954 and 1.0000. Thus most of the typical bound improvement already comes from binade scaling and excluding exact entries, although exact grouping is substantial for some tableaux. The ratio group2/active2 ranges from 0.3109 to 1.2744 (median 1). The median realized maximum residual divided by \(u\,\mathrm{group1}\) is only 0.2551, 0.2086, 0.2243 and 0.1982 at these four formats. A bound can be substantially sharper without being a calibrated magnitude predictor.

### Predicting realized paid-condition residuals

For each method/format, take the maximum of the indicated quantity over every paid tree. For the leading-grade comparison, restrict the maximum to the first grade with nonzero realized leakage. Compare pairs of different constructor families within the same classical order; leading-grade pairs must also share that grade. Weighted log-ratio skill is
\[
1-\frac{\sum w\big(\log_2(E_a/E_b)-\log_2(S_a/S_b)\big)^2}
         {\sum w\log_2^2(E_a/E_b)}.
\]
Here \(E\) is the observed residual and \(S\) the putative predictor. The baseline says the two errors are equal. Orders, then constructor-family pairs, then formula pairs are balanced. There is no learned coefficient. Report rank concordance separately; omit exact target ties for rank and give predicted ties/unresolved interval comparisons half credit. All 186 cumulative formula pairs (117 order-family-pair blocks) are positive for every score; 185 have distinguishable observed ranks.

Each cell below is log-ratio skill / rank concordance.

| Cumulative maximum | q=11 | q=24 | q=53 | q=113 |
|---|---:|---:|---:|---:|
| Relative L1 | .9447/.9049 | .9646/.9249 | .9292/.9170 | .9499/.9240 |
| Relative L2 | .9521/.9153 | .9601/.8918 | .9373/.8871 | .9492/.9127 |
| Binade L1 | .9452/.8854 | .9649/.9254 | .9286/.9175 | .9483/.9109 |
| Binade L2 | .9535/.8994 | .9601/.9109 | .9383/.9029 | .9461/.9317 |
| Active L1 | .9513/.9122 | .9671/.8954 | .9317/.9078 | .9504/.9217 |
| Active L2 | .9567/.9068 | .9628/.9035 | .9394/.8956 | .9459/.9328 |
| Grouped L1 | .9523/.9170 | .9675/.9056 | .9287/.9022 | .9516/.9065 |
| Grouped L2 | .9627/.9035 | .9700/.9256 | .9418/.8955 | .9550/.9358 |
| Actual signed phase | .99997/1 | 1/1 | 1/1 | 1/1 |

The corresponding leading-grade prediction is much less uniform:

| First failed grade | q=11 | q=24 | q=53 | q=113 |
|---|---:|---:|---:|---:|
| Relative L1 | .8505/.7898 | .6325/.6226 | .1877/.6665 | .7509/.7768 |
| Relative L2 | .8715/.8405 | .6102/.6359 | .0914/.6891 | .8066/.7935 |
| Grouped L1 | .8352/.7242 | .7313/.8135 | .1854/.7387 | .7898/.8407 |
| Grouped L2 | .8862/.9331 | .7197/.6919 | .1039/.7767 | .8298/.8838 |
| Actual signed phase | 1/1 | 1/1 | 1/1 | 1/1 |

Positive common leading-grade pairs number 156, 155, 150 and 170; exact target rank is determined for 135, 137, 128 and 156. Ordinary R1 has unresolved predicted ranks on 33, 38, 31 and 37 of those pairs, respectively. The actual-phase row uses the signed first-order response evaluated on the *actual* conversion; it is a format-specific oracle check, not a prediction available from a norm alone. The replay produces all subgroup, per-order, and one-family-deleted comparisons. For instance at \(q=53\), the cumulative one-family deletion range is [.8382,.9685] for R1 and [.8362,.9692] for group1. Grouping does not remove dependence on which constructor families are present.

## 3. Does grouping predict actual local coefficient-conversion error?

Reuse the previous 15 genuinely distinct application formulations in three benchmark sources, with the same detailed local error decomposition. They are geometric/continuum external, high-dimensional, and memory/electrodiffusion. There are 18,765 retained method cells and 53,825 positive same-order, same-first-failed-grade, different-family pairs. Every observed error pair has a determined non-tied rank. No ODE solve has been repeated and no new application is counted.

For grades \(n\leq 3\), \(t!\sigma(t)=n!\) for every tree. Multiply each normalized residual or derivative score at that grade by \(h^n/n!\). The common \(u\) cancels in log ratios. Compare the leading-grade quantity and the maximum of the three grade-scaled quantities. These are deliberately unsigned and inexpensive; neither uses the elementary differentials of the ODE. The actual leading residual is the existing precision-specific \(D_q\), up to this common scale in each comparison. The three-grade diagnostic probes whether computing the next few actual residual grades, rather than only the first nonzero grade, accounts for more of the finite-step error.

The fixed no-fit \(D_q\) skill/rank is .86205/.92023. The three-grade actual-residual maximum is .95974/.93836. Under the earlier hierarchical held-domain and held-constructor weighting, the corresponding values are:

| Leading grade | Skill | Rank |
|---|---:|---:|
| Actual residual | .86442 | .91627 |
| Relative L1 | .68169 | .67763 |
| Relative L2 | .70693 | .74796 |
| Binade L1 | .69287 | .74281 |
| Binade L2 | .71530 | .75742 |
| Active L1 | .67808 | .75352 |
| Active L2 | .70910 | .76812 |
| Grouped L1 | .67463 | .74669 |
| Grouped L2 | .72484 | .80141 |

| Three-grade maximum | Skill | Rank |
|---|---:|---:|
| Actual residuals | .96288 | .92588 |
| Actual signed phases | .96288 | .92588 |
| Relative L1 | .75693 | .68144 |
| Relative L2 | .76427 | .74931 |
| Active L1 | .77090 | .75169 |
| Active L2 | .77398 | .76812 |
| Grouped L1 | .73983 | .73510 |
| Grouped L2 | .76843 | .78716 |

These are held-group weightings of the same observations, not independent trials. In particular, the 215 domain-family and 43 source-family folds each test pair directions twice when both contributing constructor families are held in their turn. The no-fit rows have identical balanced overall values under these two weightings. At binary64, the leading actual residual gives .82007 skill and the three-grade maximum .96947; the latter's gain is evidence that additional grades matter at these finite steps, not a proof of universal score superiority. Predicted L1 leading ranks are frequently unresolved when exact or interval-enclosed first-grade weight sums coincide; we report half credit, not forced strict ranks.

As a check for *incremental* information, predict the ratio of errors by the exact leading-residual ratio plus one nonnegative slope times the log-ratio contrast of each conditioning score relative to \(D_q\). Train the slope only on observations excluding the entire held domain (or source), its structural aliases, and the held method constructor family. No intercept and no other fitted variables. This measures whether any norm contains useful information not already available from the known rounded order residual. Joint held-out skill:

| Additional conditional predictor | Domain + family | Source + family |
|---|---:|---:|
| No extra predictor (actual leading residual) | .86442 | .86442 |
| Relative L1 | .86630 | .86547 |
| Relative L2 | .86966 | .86839 |
| Active L1 | .86337 | .86290 |
| Active L2 | .86820 | .86715 |
| Grouped L1 | .86294 | .86317 |
| Grouped L2 | .86605 | .86581 |

There is no robust increment attributable to grouping. The conditional fits are diagnostic only; these observations do not justify adding a fitted aggregate or a new norm to the default scorecard. Computing the signed actual residual vector (or, for inexpensive local comparisons on this particular panel, its first few grade maxima) remains more informative. The grouped first-order bound is useful when the conversion phase is not yet known, or for an analytic perturbation bound, but it neither predicts arbitrary deterministic roundoff nor replaces the contextual signed local/global coefficient-error transport.

## 4. Reproduction and limitations

The two scripts independently reconstruct all inputs from the existing repository siblings; they do not read an external catalogue over the network or run new ODE solutions. The exact input file hashes and deterministic raw JSON hashes are recorded in the receipts. The normal replay does not need to preserve the larger generated JSON. Each script also supports an optional output path for inspection. The independent replay used Python 3.12.16, gmpy2 2.3.2, python-flint 0.9.0 and NumPy 2.3.5. The previous source packets' other Python dependencies must be available.

    bash reproduce.sh

Primary receipt: 2,180,742 raw bytes, SHA-256 ee5d6c99a2b099b6ebfbceb5382a3ef055e038096282e9193b92c53a2bb20729.

Local archive receipt: 127,264 raw bytes, SHA-256 232cad8e85ef9b7e2432d9a2f4c7f4ad70cad240fb7b4ece5a94780211f00966.

Both receipt checks passed in independent fresh processes. The local script pins the exact bytes of the primary helper and recomputes the grade-three profile; it does not require the generated full paid-tree profile file. The statistics are finite-corpus benchmarks, not estimates of population explained variance; within-order pairwise log skill is neither matrix PCA variance nor a whole-trajectory error-prediction result. Floating statistics are separate from the exact class and order-condition calculations. The precision results assume the original coefficient-conversion semantics, not independently rounded stage clocks, finite exponent overflow/underflow, balanced conversion, reordered summation, or a chosen implementation of RK stage arithmetic.
