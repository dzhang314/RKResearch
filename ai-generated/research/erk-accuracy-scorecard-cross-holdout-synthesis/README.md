# Runge–Kutta accuracy scorecard: cross-holdout evidence synthesis
2026-12-07. Final intrinsic-scorecard synthesis; no new numerical solves, method counts or application counts.

## 1. Recommendation and interpretation

The scorecard has stabilized in two senses: the same small set of **distinct mathematical error mechanisms** survives repeated comparison, and selecting or fitting more static scalar diagnostics has not yielded a reproducible improvement across independent protocols. This is not evidence for a universal low-dimensional predictor of realized ODE error.

For an exact explicit method of ordinary order \(p\), keep:

1. **Principal truncation:** the signed rooted-tree residual vector
   \[
   r_t\coloneqq t!\,\mathbf b^\top\!\boldsymbol\Phi_t(A)-1,
   \qquad |t|=p+1, \tag{1}
   \]
   summarized by \(D_\infty\coloneqq\max_{|t|=p+1}|r_t|\). The conventional B-series coefficient vector \(e_t=r_t/(t!\sigma(t))\) and its Euclidean norm remain useful literature-compatible alternatives. Neither normalization universally dominates.
2. **Linear specialization:** the stability polynomial, exact linear order, and first nonzero chain defect. This is a specialization of truncation, not an independent fourth statistical factor.
3. **Coefficient conversion at specified precision:** the actual signed elementary-weight differences under conversion, not only a Jacobian condition number. If the binary significand has \(q\) bits, \(u=2^{-q}\), and \((\widehat A,\widehat{\mathbf b})\) are the actual rounded coefficients, write
   \[
   d_t(q)\coloneqq
   \frac{\widehat{\mathbf b}^{\,\top}\!\boldsymbol\Phi_t(\widehat A)
         -\mathbf b^\top\!\boldsymbol\Phi_t(A)}{u\,\sigma(t)}.
   \tag{2}
   \]
   Display the first nonzero grade and its maximum magnitude. Retain all four signed conventional coefficients through grade three (consistency, second chain, third chain and third bush). For order at least three, some residual occurs by grade three in any finite binary representation because the exact third chain weight \(1/6\) is not dyadic. Finite-step comparison should use the actual \(u h^{|t|}d_t(q)\), not only the leading grade.
4. **Arithmetic execution:** the existing direct-Butcher reference-test small-step increment energy \(K_0(q)\), only under its stated operation, rounding and RHS-storage convention. Report as a conditional screening diagnostic, not a claim of deterministic or endpoint accuracy. Output weight norms and absolute-path/full-tree sensitivity are optional inexpensive or rigorous worst-case diagnostics, not additional universally predictive default columns.

Keep the four already agreed absolute-stability geometry measures alongside these, on the *intended* exact stability polynomial. They are not truncation or arithmetic-error norms. When needed, examine the actual stored polynomial at relevant spectra rather than interpreting a tiny geometry discontinuity as decisive numerical failure.

### What “explained” means in this report

For two same-order, distinct-constructor-family methods in an identical context, let \(y=\log_2(E_a/E_b)\) and \(x=\log_2(S_a/S_b)\), where \(E\) is a measured **specified error channel** and \(S\) its fixed predicted magnitude. The comparative skill is
\[
\mathcal S\coloneqq
1-\frac{\sum w(y-x)^2}{\sum wy^2}.
\tag{3}
\]
The denominator is the error of predicting equal magnitudes, with hierarchical domain/subtype/structure/model/order/family-pair weighting. Positive ratios are required; no logarithmic pseudocounts. A negative value is worse than the equal-error baseline, not a negative physical variance. Rank/sign concordance is separate and counts predictor ties as half credit, with observed ties omitted.

For the cross-precision fixed-work test alone, subtract the trivial \(q53\) versus \(q24\) unit-roundoff factor \(29\) from both log ratios. Its baseline is thus proportional-to-unit-roundoff scaling.

A **held domain plus constructor family** fit excludes both entire groups from training; source-plus-family excludes the source and its declared aliases as well. Some comparisons are fixed zero-fit formulas; others fit only individual channel scales in training, never the total error. The latter must be labeled calibrated. A pair appearing in both held-family orientations is still one underlying pair. Neither (3) nor its channel-wise or joint values is a population variance fraction, percentage of methods ranked correctly, or PCA eigenvalue fraction.

## 2. Evidence inventory, with overlap explicitly accounted for

The following are the main distinct **protocols or estimands**, not independent samples to add. Repeated states, mesh/step/tolerance regimes, formats, method pairs, and reanalyses of an archive add no new ODE mechanism. Exact tableau aliases are removed in the principal comparison. The benchmark lane separately maintains the structural/application census and contextual-predictor ledger.

| Protocol | Exact retained support | Relationship to other evidence |
|---|---|---|
| Early application-profile PCA | 64 formulations: 48 atlas + 16 Earth | Exploratory compression; subset of the later 74-formulation broad panel. |
| Broad local application medians | 74 named formulations: 48 atlas, 16 Earth, 10 spatial; 18 external p5–8 rational formula entries, 7 conservative constructor families; 3,996 method-format cells, 10,878 same-order distinct-family pairs, 7,178 same-leading-leakage-grade pairs | One protocol across source blocks, not 74 new applications per later analysis. The ten-p5-method normalization result is a subset. |
| State-ensemble increment RMS | 43 formulations: 28 discovery + 15 gap-holdout; the 18 method entries/7 families | Distinct RMS estimand over nested states, with overlap in formulation and method inventories. 126 eligible double domain/family folds for arithmetic candidate selection. |
| Later detailed matched local panel | 15 formulations; 51 distinct ordinary exact/reconstructed formula entries, 22 conservative families; 18,765 matched cells, 66,660 same-order distinct-family pairs; 53,825 same-leading-grade positive coefficient pairs | Five geometric/continuum workloads shared by two method inventories are joined, not counted twice; add five high-dimensional and five memory/electrodiffusion formulations. Exact He–Huang QD4/classical RK4 alias counted once. Declared ID/structure-disjoint from the 74-formulation broad panel. |
| Same-grid endpoint subset | Ten formulations (five high-dimensional, five memory), 2,070 q11/24/53 cells, 7,050 pairs | Subset/repeated horizon of detailed panel; 510 q113 memory and 540 highdim 2H endpoint observations are separate nested regimes, not independent models. |
| Signed true-path global propagation | Five memory formulations, 51 formulas/22 families, 2,040 cells across four formats; primary 1,530 q11/24/53 cells, 5,580 pairs; 110 domain/family folds | Subset of same-grid endpoint archive (+ q113 controls). Uses retained 65-node true-flow paths, not a fresh ODE cohort. Initial covariance ablation uses the same 2,070-cell ten-formulation common archive, not an independent full signed-path test. |
| Fixed RHS-work endpoint/precision transfer | Nine existing formulations, 16 nested state workloads, 26 literal-matched formulas, 2,496 q24/q53 cells, 3,168 same-format pairs (2,640 same first-leakage grade), 1,248 same-method format contrasts; 136 domain/family and 34 source/family folds | Different cost/horizon protocol, partly overlapping earlier model sources; four unmatched internal formulas excluded. No extra mechanism count. |
| Same-stability-polynomial controls | Two eight-formula control cohorts at prescribed sixth-degree coefficients \(1/720,1/800\), disjoint mixture-parent sets; 50 originally archived atlas formulations. Separate eight p4/s4 methods on 48 existing formulations (47 informative). | Deliberately matched polynomial/optimized controls, not independent published pedigrees. Test whether a norm distinguishes otherwise closely related methods. |
| Later compact external holdouts | Analytic, transport/chart, stiff/curvature, removable RHS and diffusion/kinetic/game receipts | Separate summary-only evidence: no invented raw joint folds, do not add aliases or repeat regimes. Their detailed sample ledger is maintained by the benchmark lane. |

## 3. Principal truncation: robust default, non-universal ranking

On the ten published p5 methods and 74-formulation subset, the weighted no-fit paired-log magnitude skill is:

| Normalization | L1 | L2 | Maximum |
|---|---:|---:|---:|
| Conventional B-series | .71791 | .77716 | .78832 |
| Unscaled (relative) | .76601 | .80905 | .80634 |

Corresponding rank concordances are (.88542, .89810, .88542) and (.88542, .89810, .90911). Thus unscaled L2 has the best magnitude result in this subset, while unscaled max has the best ranking. Spatial-only conventional L2/max slightly beat unscaled alternatives, and leave-constructor sensitivity is effectively tied between them.

The broader p5–8 and later p4–12 protocols strengthen the case for preserving the max **as a compact display**, not replacing the signed vector:

| Fixed no-fit score | 74-formulation broad skill/rank | 15-formulation later skill/rank |
|---|---:|---:|
| Conventional L1 | .653/.867 | .585/.761 |
| Conventional L2 | .688/.861 | .559/.753 |
| Conventional max | .685/.861 | .504/.768 |
| Unscaled L1 | .683/.867 | .667/.785 |
| Unscaled L2 | .717/.863 | .685/.795 |
| Unscaled max | .689/.870 | .691/.814 |

Under the distinct, double-cold-start weighting:

| Fixed score or training-only choice | Broad held domain+family (133 folds) | Later held domain+family (233 folds) | Broad held source+family (21 folds) | Later held source+family (47 folds) |
|---|---:|---:|---:|---:|
| Conventional L2 | .791 | .693 | .776 | .693 |
| Unscaled L2 | .824 | .780 | .805 | .781 |
| Unscaled max | **.829** | **.803** | **.807** | **.803** |
| Choose among six by training skill | .797 | .791 | .779 | .771 |

The max rank is .905 and .873 in the respective domain/family folds. These differ in weighting from the overall table; do not interpret the higher number as improvement caused by holding data out. Removing any whole domain gives fixed-max overall skill ranges .680–.717 broad and .680–.723 later; removing any family gives .601–.832 and .549–.786. Removing all exact-nearby reconstructions leaves later max .679 vs conventional L2 .506. At fixed RHS work the same default predicts isolated truncation with .723 skill, versus .557 conventional L2 in the earlier fixed-work summary.

**Linear specialization:** on the constant-autonomous affine, same-linear-grade subset, chain defect gives .998075 skill and perfect rank, versus .699 generic max. All 21 eligible broad domain/family selection folds choose chain; held skill .998294. A fixed-work affine moment case gives .9840. Variable/time-dependent affine and nonlinear fields need not follow this.

**Close-method obstruction:** the prescribed equal-\(R\) convex pedigree controls make all six unsigned norms weak. For \(1/720\), the best conventional score has negative magnitude skill (−.060, L2) whereas best unscaled max is +.075 with only .638 rank. At \(1/800\) even best unscaled skill is negative (−.011, max); conventional max −.572. The same-\(R\) eight-method p4/s4 comparison has unsigned rankings only around .525–.545, whereas signed grade-five elementary-differential contraction gives .971/.986. This contextual result resolves an actual sign/magnitude obstruction, not a better unsigned intrinsic norm. Exact same-polynomial opposite-sign residual realizations already disprove any universal unsigned ranking.

**High-order limit:** later p9 has only one independent constructor pair, p12 only three. Their static norms predict poorly, despite many repeated method/state/step observations. In four separately published compact later panels, conventional L2 beats unscaled max at p10 in all four; max fails at p9 in three and p12 in three. Signed first-two-grade contraction in those p5–12 panels instead reports skills .8995–.99999985; additional diffusion/kinetic/game panel .99368–.99999995. These are problem-conditioned finite-step projections, not another scalar intrinsic result. Main evidence still favors a transparent default and optional alternative norm, not universal metric dominance.

## 4. Actual coefficient storage: strongest simple precision-dependent measure

A rounded tableau's first failed grade has an exact arithmetic origin. It is much more informative than worst-case differentiable sensitivity when actual stored coefficients are available. The first three signed grades cost only four elementary weights. Different grade residuals scale as different powers of the step.

| Independent target/protocol | First grade | First-three step-scaled max | Qualification |
|---|---:|---:|---|
| 74-formulation local, 7,178 same-grade pairs | .96573 | .96487 | No gain; later grade dominates at either tested step in only 134 of 3,996 cells, both in 18. |
| Same broad archive, all 10,878 positive pairs | .93379 | .93337 | No improvement at fixed weighting. |
| 15 detailed local formulations, 53,825 same-grade pairs, held domain+family | .86442 | .96288 | Significant improvement; does not transfer back to the broad local protocol. |
| Fixed-work endpoints, 2,640 same-grade pairs | .86926 | .97716 | Improvement survives deleting every domain (max-3 .97456–.98430) or family (.93631–.98265). |
| Fixed-work endpoints, all 3,168 pairs | .97559 | .99111 | Coefficient channel only, not total error. |
| Fixed-work normalized precision contrast, 1,248 pairs | .93160 | .97498 | Removes trivial factor \(2^{29}\); rank .774→.805. |

At fixed work, per-order same-grade improvement is especially marked for p7 (.91424→.98864), p9 (.76124→.91723) and p12 (.21113→.87859), but these high orders still have limited independent pedigree support. The two source blocks both improve (.93510→.99326 and .79640→.95934). The norm choice among max, L1 and L2 is small relative to retaining more grades. Keep the signed spectrum and assess relevant powers of \(h\), rather than inventing a new universal aggregate.

Raw full-tree coefficient conditioning gives only −.450 and .157 on the original broad/later same-grade comparisons, versus actual leading .966 and .862. A conditional \(D_{1,\max}\) sensitivity correction reduces later held residual SSE 35.91% (.86132→.91111 calibrated skill), but worsens broad SSE .34%, becomes essentially neutral for nonnegative-weight methods, and transfers broad→later only .76% in residual SSE. Its later-to-broad correction deteriorates 6.47%. This is a cancellation-risk diagnostic, not robust additional scorecard dimension.

The exact grouped-mantissa study used 51 tableaux, 35,738 paid tree rows times four formats (142,952 rigorous checks). The median grouped first-order absolute bound is .643 of ordinary L1 but .995 of the already active-binade bound. On identical local pair support, adding grouped L1 after actual leading leakage gives held skill .86294/.86317 (domain/source + family), grouped L2 .86605/.86581; neither improves upon ordinary relative L2 .86966/.86839. The grouped first derivative can be exactly zero while a higher term is nonzero: rounded 3/8 has fourth-grade residual \(u^2/8\). This explains why sharper adversarial bounds need not predict realized binary phase; keep actual signed residuals.

## 5. Arithmetic: screening under a declared reference experiment, not universal prediction

| No-fit arithmetic descriptor | Broad realized local medians (74) | Later realized local increments (15) | State-ensemble increment RMS (43) |
|---|---:|---:|---:|
| K0 | .301 | .852 | .828 |
| Sum absolute rounded weights | .294 | .860 | .677 |
| Euclidean rounded weights | .297 | .863 | .710 |
| Absolute path at radius one | −.906 | .465 | −3.286 |
| Full-tree relative conditioning | −2.550 | −.201 | −8.577 |

K0 is selected in all 126 eligible domain/family folds for the declared many-state RMS experiment, with .847 held skill (oracle candidate selection .849) and .906 rank on the fixed nested primary statistic. The broad actual single-increment held score is only .417. In the later actual-increment cohort, \(\|\mathbf b_q\|_2\) marginally beats K0 under double folds (.853 vs .827). For nonnegative output weights, K0 realized-increment skill collapses to .0193 broad and .0145 later. An extra fitted weight-norm correction helps the specific native state-ensemble RMS target (.86689→.89648), but worsens later actual native increments (.87335→.86407). No transfer supports a universal extra column.

Fixed-work actual endpoint arithmetic is still harder: using K0 with coherent increment accumulation has −1.69449 comparative skill, independent increments −1.68794; state-update scales \(u\sqrt N\|\mathbf y_0\|_{\rm RMS}\) and \(Nu\|\mathbf y_0\|_{\rm RMS}\) have .02841 and .04486, ranks around .54. After removing the trivial q24/q53 unit-roundoff factor, all four phase skills are approximately zero. No intrinsic scalar appears to predict deterministic RNE phase or cumulative arithmetic error across implementations, step counts and fields.

This failure does not invalidate the exact absolute-path, full-tree Jacobian, grouped-mantissa, or conditional stochastic/energy theorems. Their domains of applicability are different. Positive screening for severe cancellation is valuable; an error expectation under declared independent rounding or state sampling is not a guarantee for a realized deterministic solve.

## 6. The three channels are complementary, but PCA is not predictive skill

Early pooled 64-formulation PCA used within-order standardized error profiles. Rank eigenvalue fractions were .59461, .13223, .07839 for the first three, totaling **80.523%**. Log-magnitude profile fractions were .72939, .12281, .04494, totaling **89.714%**. Only the first two rank and first one log eigenvalues exceeded the blocked 95% permutation cutoff. The low-dimensional compression is meaningful, but these are descriptive empirical eigenvalues, not a proven number of independent mechanisms.

Early three-component bicross matrix completion on held constructor/source blocks gave .71687 rank-profile and .83488 log-profile reconstruction skill (held-domain .72297/.83925). It permits other measurements of the same methods and models; it is not a zero-shot prediction from the intrinsic scorecard.

A separate same-leading-grade common-positive-channel ablation has broad/later 7,178/53,825 pairs and weighted coverage .750/.753. Each score is best on its corresponding channel:

| Score | Broad truncation / coefficient / arithmetic | Later truncation / coefficient / arithmetic |
|---|---:|---:|
| Unscaled max | .698 / −.982 / −9.696 | .695 / −1.275 / −2.158 |
| Actual Dq | −.136 / .966 / −5.852 | −.547 / .862 / .446 |
| K0 | .082 / .164 / .241 | −.462 / .648 / .861 |

Observed three-channel log-ratio correlation matrix eigenvalues are (1.312, 1.040, .648) and (1.481, .985, .535). Even the last accounts for 21.6% and 17.8% of this three-channel standardized variation. This supports keeping the mechanisms separate despite shared cancellation dependence, but it neither proves exactly three empirical latent axes nor assigns an additive explained-variance percentage to each chosen measure.

### The direct answer: how much actual total-error variation do the scores predict?

The **matched same-total-target** study uses the detailed 18,765 local cells/66,660 pairs (235 domain+family and 47 source+family folds) and the 2,070 stored endpoint cells/7,050 pairs (145 and 29 folds). All four observed component channels are available. Fixed proxies are \(h^{p+1}D_\infty,\ u h^kD_q,\ u hK_0\) with a common coherent-step multiplier for endpoints. Joint RSS is a transparent diagnostic, not recommended as a new score.

| Same actual total log-ratio target, held domain+family | Local increment skill/rank | Same-grid accumulated endpoint skill/rank |
|---|---:|---:|
| Intrinsic three-proxy RSS, no fit | .66997/.74166 | .64467/.70510 |
| Train only corresponding component scales, pooled | .75308/.74246 | .71329/.70080 |
| Train each component's order-specific scale | .75472/.74591 | .70738/.69476 |
| Plus coefficient-routed Cp correction | .76845/.74698 | .70630/.69590 |
| All four actual component magnitudes, RSS oracle | .98503/.90018 | .99767/.96538 |

Thus directly predictive comparative skill is approximately **67% local/64.5% endpoint uncalibrated, 75.5%/71.3% with strictly training-only component calibration**, not the 80.5%/89.7% PCA fractions. These percentages are relative to the equal-error log-ratio baseline for this archive; no additive per-score decomposition or general population inference. Held-source+family results corroborate (.71960 local order-calibrated, .72132 endpoint pooled). Routing Cp into coefficients removes 5.60% of remaining local SSE (+1.37 skill percentage points) but increases global SSE .37%; direct monotone three-score fit is weaker (.493/.231) and gives zero Cp slope in every primary fold. Another universal aggregate is not supported.

The stronger oracle measures magnitudes the predictor would need to know; it is not available from a tableau. In balanced individual cases signed channels can cancel drastically, and a total-error ranking can reverse every unsigned sum/RSS/max oracle. The benchmark lane's recent exact triad counterexample is an independent illustration, not another intrinsic score. Input conversion is a separately observed non-tableau contribution, not silently merged into arithmetic.

### Why total-endpoint performance remains protocol-dependent

The new fixed-work cross-precision reanalysis (2,496 cells, 3,168 pair comparisons) deliberately focuses on actual accumulated arithmetic, not a local increment. With training-only channel scales, intrinsic increment-based total diagnostics have negative skill (−.513 domain+family / −.350 source+family). Switching to the simple state-update scale gives .358/.232, and retaining first three coefficient grades increases this to **.473/.345** (rank .579/.584). The all-five-observed-channel RSS oracle is .977/.978. Observing grid/input magnitudes adds negligible incremental predictive benefit. Normalized q24/q53 total precision contrast gives .638/.443; held-domain coarse work budget 64 gives .680, fine 1024 only .147. This is strong evidence against advertising 70–80% total-error skill as universal.

On the different five-memory-path signed-global subset, using problem-conditioned signed four-grade truncation and six-grade leakage propagation with known input and declared covariance gives **.903935** comparative endpoint skill, compared to intrinsic .578118; arithmetic magnitude oracle .994938, all actual norm oracle .995812. The deterministic T4/C6 skills are .999999433/.994675, both rank one. But its arithmetic covariance alone is only .519372; initial-only covariance transfers from memory .56517 to high-dimensional .04860, and joint held-source skill deteriorates. This diagnoses the remaining limitation, rather than establishing a new static score.

## 7. What is and is not finished

The original goal of a small, transparent reporting ensemble with few arbitrary choices is met to the extent supported by current evidence. Signed vectors, separate exact coefficient conversion, and conditional execution energy should be retained. No new default static score or normalized weighted aggregate is warranted.

Remaining genuinely different validation targets: independent *practical* high-order pedigrees (especially p9/p12 and same-\(R\) controls); actual native arithmetic and implicit solver conventions; nonlinear/stiff global propagation and long-time/observable objectives; exact step/event/clock implementation, nonlinear coordinate and unit scaling; and additional application mechanisms only when genuinely structurally novel. The recent paired/triad exact arithmetic estimates, interval certificates, signed finite-step and transport predictors are promising contextual tools. They require actual problem, stage, residual or additional precision information and do not solve the universal intrinsic ranking problem. The companion benchmark synthesis records their exact counts and reference/target semantics.

Intended versus stored stability is separate. In the 51-tableau q53 study, 13 of 31 positive intended imaginary reaches collapse to zero after exact coefficient conversion (12 at q113). The frozen-mode guard examines 2,580 endpoint-format cells (including 510 separate q113 memory observations) and catches both gross observed common-format endpoint failures, but q24 tiny losses can be harmless. Exact rational order-two constructions preserve every paid order condition despite nonconvergent real/imaginary/half-disk reach; tangent radius is continuous under the stated assumptions. This motivates a contextual stability guard, not a fifth universal accuracy score.

## Reproducible source ledger

This report is a synthesis of existing replayed evidence, not another statistical run. Public research directories (when materialized) are under ai-generated/research; exact notes and source hashes belong to the existing sealed packets, not this prose.

- erk-accuracy-scorecard-revalidation — core broad/later/RMS support, no-fit normalization and double cold-start, channel complementarity. Raw receipt f0b1a4ed18f4955ee36e38f42dd181649b8c041bdc9bae9a9df02a04231ec1be.
- erk-accuracy-scorecard-conditional-sensitivity — fixed prior candidates and conditional/transfer exclusions. Raw receipt 3226d449e71557bb39e9fad67d2a2db1b6145db8c0339d907623f8f849d0919c.
- erk-accuracy-grouped-mantissa-conditioning — exact grouping and archived local comparison. Raw receipts ee5d6c99a2b099b6ebfbceb5382a3ef055e038096282e9193b92c53a2bb20729 and 232cad8e85ef9b7e2432d9a2f4c7f4ad70cad240fb7b4ece5a94780211f00966.
- erk-accuracy-three-grade-residual-validation — broad-vs-fixed-work transfer. Raw receipt 7c5de51313446f0154dc7b97dba8d06b407f7acaa0a7b3990b291d9b05f32d4f.
- erk-accuracy-cross-channel-cancellation, JOINT.md — matched joint-total target and oracle controls. Local/global/joint raw receipts c0d73ec8637b1472614f6e916276a2224f6031f7b74c0cce6166c8527bc8534b, c7a750006950271feb074b4ae93c72e22eff28d6ec857d7a032662d3779c8824, ee4f3db708250e9da968251215f5cbb048c403f1d99a59759e26dcbc14c3ba5a.
- erk-accuracy-signed-global-propagation — one-source signed path, independent initial-covariance source ablation, frozen-q11 instability. Primary raw receipt c7e101f75ed45ece139564b3668c3b8df1ee39fa8908289ba10c0c7069361453.
- erk-accuracy-fixed-work-precision-scorecard — new protocol transfer, exact normalized binary contrast and overall scorecard. Raw receipt a6a0cc83e6af76dccbaeae37b3b790602119d572fabaf0591e43d6ca403922f2.
- erk-accuracy-format-stability-guard and erk-stability-reach-continuity-tangencies — exact format conversion, frozen spectral guard and radius continuity counterexamples. Raw receipts 8bf1237d6fb39e6cf99af1c730c4b130fd4d229b0b89e3aca8e5c45b604ae882 and 33b490b4bd60ef2ecbe6aafbba74bc1c6795d8095b1089a7bb839163ae3880c5.

The early PCA, ten-p5-method normalization, matched-polynomial controls and direct fixed-RHS-work results are earlier existing evidence, retained as accurately labeled subprotocols rather than double-counted in these receipt totals.