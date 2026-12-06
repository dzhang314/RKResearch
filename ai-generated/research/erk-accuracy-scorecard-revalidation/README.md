# Revalidating the intrinsic RK accuracy scorecard

## Recommendation

The evidence supports **three distinct local error channels**, with a separate linear specialization of mathematical truncation. It does not support combining them into a weighted accuracy index or counting every alternative norm as a new independent measure.

For an exact order-\(p\) explicit method, preserve the signed principal rooted-tree residual vectors:
\[
 \begin{aligned}
 r_t&\coloneqq t!\,\mathbf b^\top\!\boldsymbol\Phi_t(A)-1,\\
 e_t&\coloneqq\frac{r_t}{t!\sigma(t)},
       \qquad |t|=p+1 .
 \end{aligned}                                             \tag{1}
\]
The conventional coefficient \(e_t\) multiplies the elementary differential in the actual leading B-series error. The unscaled residual \(r_t\) measures the discrepancy relative to the exact order condition. Neither normalization defines an intrinsically preferred probability distribution over ODEs or a universal state-space norm.

For a compact display retain
\[
 D_\infty\coloneqq\max_{|t|=p+1}|r_t| .                     \tag{2}
\]
The unscaled Euclidean norm and conventional Euclidean principal coefficient norm remain useful alternatives, not additional error mechanisms. In particular the conventional norm is a standard way to report the literal B-series coefficient vector. The signed vectors themselves are indispensable for close, same-stability-polynomial methods.

For the **linear specialization**, retain the stability polynomial \(R\), its order of agreement with \(\exp\), and the first nonzero chain discrepancy. These are derived from the same exact tableau and are especially useful for constant autonomous affine problems. The four previously agreed absolute-stability region measures remain unchanged; they quantify a different property from the magnitude of the linear approximation error.

For **coefficient conversion**, specify binary significand precision \(q\) and round the actual tableau once to \((\widehat A,\widehat{\mathbf b})\). With \(u=2^{-q}\), define
\[
 \begin{aligned}
 d_t(q)&\coloneqq
 \frac{\widehat{\mathbf b}^{\,\top}\!\boldsymbol\Phi_t(\widehat A)
       -\mathbf b^\top\!\boldsymbol\Phi_t(A)}{u\sigma(t)},\\
 k_q&\coloneqq\min\{|t|:d_t(q)\ne0\},\\
 D_q&\coloneqq\max_{|t|=k_q}|d_t(q)|.
 \end{aligned}                                             \tag{3}
\]
Larger leading grade is preferable asymptotically; compare the magnitude within the same grade. Actual finite-step rankings between different grades require step and derivative information.

**An exact simplification.** For every real method of order at least three rounded to finite binary coefficients, \(k_q\le3\). The rounded third chain elementary weight is dyadic, whereas the exact one is \(1/6\). For both rooted trees of order three and for the unique trees of orders one and two, \(t!\sigma(t)=|t|!\). Consequently the leading unscaled maximum (unit-roundoff normalized) is exactly \(k_q!D_q\). Thus the conventional and unscaled leading leakage magnitudes yield identical within-grade ratios and grade-aware ordering. There is no reason to add a separate leakage-normalization column. This assertion concerns the actual dyadic coefficient representation, not a general real coefficient perturbation or a method of order below three.

For **arithmetic execution**, retain the previously defined conditional small-step energy \(K_0(q)\) from the [scorecard synthesis](../erk-accuracy-scorecard-synthesis/), equation (5). It uses the actual rounded coefficients, direct Butcher separate multiply/add order, exact multiplication exceptions, signed output prefixes, stage state and once-rounded slope stores. Its useful interpretation is expected increment RMS under the specified reference arithmetic convention. It is not an invariant under algebraically equivalent implementations and is not a deterministic RNE error theorem. The Euclidean norm of the output weights is a reasonable inexpensive warning/alternative; another independent scalar column is not clearly justified. The absolute path polynomial \(W\) and full-tree relative coefficient condition number \(C_p\) remain rigorous worst-case diagnostics, not substitutes for this probabilistic execution quantity.

The recommended display thus contains one generic mathematical truncation magnitude (with the conventional alternative available), the linear specialization, one exact format-indexed leakage grade/magnitude, and at most one explicitly implementation-conditioned arithmetic measure. Keep order, stage count, the four stability-region numbers and the signed underlying data separately. No normalized aggregate of unlike error channels is introduced.

## Reanalysis of existing observations

This packet performs no ODE evaluation. It uses three separate established protocols:

| Protocol | Named formulations | Constructor families | Distinct formula entries | Error observations |
|---|---:|---:|---:|---|
| Broad application medians | 74 | 7 | 18 | Archived local medians |
| Later matched local cases | 15 | 22 | 51 | Same state, step and format |
| State-ensemble RMS | 43 | 7 | 18 | RMS over nested input-state samples |

The 74 applications use the atlas, Earth and spatial panels, excluding the two previously declared alias controls. The later panel joins the geometric-continuum and external-exact-order experiments on their **identical five frozen reference workloads**, then adds five high-dimensional and five memory-electrodiffusion formulations. The prior source hashes verify this join. The RMS protocol uses the 28 discovery and 15 gap-holdout state ensembles. The protocols have overlapping model and method inventories and different estimands; these numbers must not be added as independent ODE counts.

Only ordinary traced methods and labeled exact nearby reconstructions enter the primary analysis. No extrapolation, optimized same-family control, internal minimal-stage or failed source-audit tableau is treated as a new independent pedigree. The literal He–Huang QD4 tableau is identical to classical RK4 and is removed as an exact alias. Method families use the conservative cross-order grouping already adopted in the later memory/electrodiffusion panel, including related Dormand, Verner/DVERK and historical constructor families. Excluding the exact-nearby reconstructions is a separate sensitivity analysis.

A comparison pairs two distinct-family methods of the same order on the same case and format. Define the no-fit skill of score \(S\) by
\[
 1-
 \frac{\left\langle
    \left(\log_2(E_a/E_b)-\log_2(S_a/S_b)\right)^2
       \right\rangle}
      {\left\langle \log_2(E_a/E_b)^2\right\rangle} .
                                                               \tag{4}
\]
The baseline predicts equal positive error magnitudes. Brackets denote nested equal weighting over domain, subtype, declared structural group, formulation, order and unordered constructor-family pair; further formula, state, step and format comparisons are nested within that leaf. No fitted slope or log floor is used. Exact-zero errors may participate in ranks but not positive log ratios. For a fair magnitude comparison, every candidate in a channel uses the same eligible pairs. In particular coefficient magnitude skill uses the same-leading-grade subset for every candidate. Rank ties in the predictor receive half credit; true ties are omitted. These statistics are not PCA fractions or population explained variance.

Two genuinely distinct transfer checks are reported:

- Fixed-score sensitivity on each held domain and family and after deleting each whole group.
- Double cold-start choice: remove both a held application domain (or source, including its declared structural aliases) and a held constructor family from training, choose the best of the frozen scalar formulas by training skill, and evaluate only on the held domain involving that family. This chooses a formula identity, **not** fitted coefficients. Weight held domains equally and held families equally within them. The two symmetric orientations in which a pair tests each of its families are acknowledged; these folds are not independent trials.

Because the double-fold weighting differs from the initial nested comparison, its scores should be compared **within** that fold statistic, not described as improving merely from holding data out.

## Mathematical truncation

| Score | Broad skill | Broad rank concordance | Later skill | Later rank concordance |
|---|---:|---:|---:|---:|
| Conventional L1 | .653 | .867 | .585 | .761 |
| Conventional L2 | .688 | .861 | .559 | .753 |
| Conventional max | .685 | .861 | .504 | .768 |
| Unscaled L1 | .683 | .867 | .667 | .785 |
| Unscaled L2 | **.717** | .863 | .685 | .795 |
| Unscaled max | .689 | **.870** | **.691** | **.814** |

Unscaled max wins rankings in both protocols. Unscaled L2 has slightly better broad-median magnitude skill; the later panel favors max by both statistics. Removing all exact-nearby reconstructions leaves later max skill .679 versus conventional L2 .506. None of these choices dominates every individual order or field.

The fixed unscaled max score is especially robust in the double cold-start analysis:

| Same test-fold weighting | Broad domain + family (133 folds) | Later domain + family (233 folds) | Broad source + family (21 folds) | Later source + family (47 folds) |
|---|---:|---:|---:|---:|
| Fixed conventional L2 | .791 | .693 | .776 | .693 |
| Fixed unscaled L2 | .824 | .780 | .805 | .781 |
| Fixed unscaled max | **.829** | **.803** | **.807** | **.803** |
| Choose among all six in training | .797 | .791 | .779 | .771 |

The fixed max rank concordances on the domain/family folds are .905 and .873. Selecting a norm on the remaining data does not improve this default. On the initial estimand its leave-domain deletion ranges are .680–.717 and .680–.723, while deleting one family gives .601–.832 and .549–.786. Each held domain in both protocols gives positive skill; 20 of the later 22 broad families have strictly positive max skill (the two standard p4 families have fixed max ties).

The linear specialization is not redundant. On the tagged constant-autonomous affine subset the first same-linear-grade chain discrepancy has no-fit skill **.998075** and rank concordance one. Generic unscaled max gives .699 on the same magnitude-eligible pairs. The corresponding double domain/family selection chooses the chain in all 21 folds, with skill .998294. Variable-coefficient affine and general nonlinear systems need not behave like these constant affine tests.

The aggregate results conceal important limits:
- The later p4 classical/3/8 comparison shares \(R\) and has identical unscaled max, hence skill zero and rank one-half. Conventional L2 even has negative magnitude skill on these rows.
- At p5 the later unscaled max is excellent (.9603 magnitude skill, .9839 rank); at p6 .7563/.8548 and at p8 .6475/.8979. But p9 has exactly one independent constructor pair, whose max skill is −1.283 and rank .328; p12 has three pairs and weak magnitude skill. These high-order numbers have tiny independent method support.
- In the separately published analytic, transport, stiff/curvature and removable-RHS receipts, conventional L2 outperforms unscaled max at p10 in all four panels. At p9 the max fails in three of four; at p12 it is negative in three. These summaries are retained without manufacturing raw joint held-family folds. Their original p4 summaries include the RK4/QD4 alias, so p4 is not counted again as independent evidence.
- The actual first-two-grade signed contraction in those four external p5–12 panels has skill .8995–.99999985, sometimes improving an extremely poor single leading-grade predictor. The additional independently sealed diffusion/kinetic/game panel likewise reports .99368–.99999995 over its eight orders. This is **contextual** signed prediction, not a new intrinsic scalar. The high-order failure is not resolved by choosing a different unsigned norm.

## Coefficient conversion

The format-specific grade/magnitude descriptor is much more stable than replacing it with a generic tableau condition number.

| Result | Broad median panel | Later matched panel |
|---|---:|---:|
| Dq magnitude skill, same grade | .966 | .862 |
| Grade-aware rank | .978 | .928 |
| Weighted magnitude-pair coverage | .750 | .753 |
| Dq fixed double domain/family skill | .959 | .864 |
| Number of eligible double folds selecting Dq | 133/133 | 215/215 |
| Raw full-tree Cp magnitude skill on same pairs | −.450 | .157 |

Every held domain with eligible magnitudes has positive Dq skill; so does every held family with eligible magnitudes (the p4 grade mismatch is reported separately). The positive-weight sensitivity remains strong, .974 and .947 respectively. The later p12 magnitude result is notably weaker (.259), which is evidence against ignoring actual signed higher-grade and finite-step effects, not evidence for a universal alternative.

The most recent summary-only p5–12 analytic, transport, stiff and removable panels have leading-grade same-grade skills .794–.996, conditional on their reported coverage. Their actual signed leakage contraction through grade three is much stronger, with a few stiff cases below .99. This is consistent with the simple descriptor’s role: **exact storage defect**, useful as an asymptotic reference, not a complete prediction at arbitrary finite step.

## Arithmetic execution

| Score | Broad realized medians | Later realized increments | State-ensemble RMS |
|---|---:|---:|---:|
| K0 | **.301** | .852 | **.828** |
| Sum absolute b | .294 | .860 | .677 |
| Euclidean b | .297 | **.863** | .710 |
| Unit absolute path W | −.906 | .465 | −3.286 |
| Raw full-tree Cp | −2.550 | −.201 | −8.577 |

K0’s state-ensemble rank concordance is .906 (once-rounded RHS .914). In that explicitly specified expected-increment setting it is selected in **all 126** eligible double domain/family folds, with held skill .847 (oracle .849). The fixed broad realized-median double-fold skill is .417 versus .387 for training-selected arithmetic candidates. In the later realized panel the simpler Euclidean output weight norm is marginally better (.853 fixed double-fold skill versus .827 for K0), and training selection does not improve it (.836).

These aggregate numbers do **not** justify a universally predictive arithmetic scalar:
- Restricting to methods with nonnegative rounded output weights reduces realized-increment K0 skill to .0193 broad and .0145 later. Most of the apparent success concerns strongly cancelling methods. For the many-state RMS protocol the positive-weight subset is better (.488 full, .564 oracle), but still substantially weaker than the full sample.
- Later per-order native K0 skills are .431 at p5, .828 at p6, .886 at p7, .817 at p8, .902 at p9, but just .256 at p10 and .071 at p12. The last two have independent high-order pedigrees but limited support. The latest summary-only panels similarly show weak p10/p12 arithmetic skill.
- Stored-state error is a different target. K0 skill is negative in many stored channels, including the state-ensemble stored error; method ratios are often close to one, so the equal-error baseline denominator is small. A very negative normalized skill here does not mean every stored error is large.
- Exact RNE phase reversals, native/FMA and anchored-output comparisons, rounded-once versus literal RHS implementations, and actual q-specific coefficient storage all establish representation dependence. A static expected-energy score does not determine deterministic rounding rankings.
- \(W(\rho)\) and \(C_p\) retain their exact worst-case conditioning meanings. They are valuable for diagnosing escaping internal coefficients or adversarial perturbations. Their lack of RNE prediction does not invalidate those theorems. A scalar radius W(1) is one arbitrary evaluation of a richer polynomial and should not become an extra default RNE score.

## Are the three observed channels redundant?

On common positive-error cases with the same binary leakage grade, the following matrices compare each fixed score (rows) against all three actual target channels (columns). This is a no-fit ablation, not a fitted combination or additional independent sample.

Broad, weighted coverage .750 (7,178 eligible nested comparisons):

| | Truncation | Coefficient conversion | Arithmetic increment |
|---|---:|---:|---:|
| Unscaled max | **.698** | −.982 | −9.696 |
| Exact Dq | −.136 | **.966** | −5.852 |
| K0 | .082 | .164 | **.241** |

Later, weighted coverage .753 (53,825 eligible nested comparisons):

| | Truncation | Coefficient conversion | Arithmetic increment |
|---|---:|---:|---:|
| Unscaled max | **.695** | −1.275 | −2.158 |
| Exact Dq | −.547 | **.862** | .446 |
| K0 | −.462 | .648 | **.861** |

Each descriptor is best on its own channel. In the later panel coefficient and arithmetic errors share considerable cancellation dependence, but neither descriptor replaces the other. Symmetric actual log-ratio correlations (truncation/coeff, truncation/arith, coeff/arith) are −.068,.309,.104 broad and −.040,−.093,.462 later. After the three own-score predictions, the corresponding residual correlations are −.178,−.008,.014 and .167,.204,.542.

The eigenvalues of the **three observed channel** correlation matrices are (1.312,1.040,.648) and (1.481,.985,.535). The smallest component still accounts for 21.6% and 17.8% of their standardized variation. This is not PCA over the entire space of ODE errors, not proof that there are exactly three latent error directions, and not variance explained by the proposed scores. Together with the ablation and the distinct mathematical definitions it argues against merging these three descriptors.

## What remains unresolved

1. **Signed error geometry and finite steps.** A generic scalar principal norm works tolerably across disparate ordinary methods, but cannot resolve close equal-polynomial methods, signed cancellations or unusually small leading elementary-differential contractions. Exact opposite-sign principal residual constructions already prove the obstruction to universal unsigned rankings. The scalar linear norm-ball envelope and sharp all-normed-space nonlinear derivative-ball B-series envelope have precise class-conditional interpretations. The newly certified signed polynomial, analytic and real weighted local errors can be much sharper for an actual field; these use the problem, not a new universal scalar metric. No canonical coordinate scaling or tensor norm has been shown to make an unsigned ranking universal.

2. **State norm, observables and coordinates.** Nonlinear charts of the same physical ODE can change exact RK errors even at fixed R; positive diagonal unit changes can reverse a state RMS ranking while the physical numerical solution commutes exactly with the binary rescaling. The newest diffusion/kinetic/game holdout distinguishes state error from conservation and scalar observables: a local order-five game comparison favors one method by 14.63 times in state RMS but the other by about 50 times in conserved-product drift. Affine invariants can be preserved exactly by all tableaux while state errors differ substantially. These objectives should remain application-conditioned, not additional universal smooth-error columns.

3. **Local versus global and computational work.** Propagated signed leading errors can reinforce or cancel over a trajectory; the fixed-time, long-time observable and adaptive work studies confirm that these are not interchangeable. Step-doubling and embedded estimators have their own finite-step and rounded-leakage failure regimes. A method that wins local truncation can lose at equal actual RHS work or a chosen tolerance. More work may even increase low-format stored error. We lack a universal intrinsic predictor of global, invariant, or adaptive performance.

4. **Nonsmooth events, stiffness and order reduction.** Smooth B-series principal defects do not capture hybrid resets, event localization, discontinuous slope regimes, or stiff/time-dependent boundary order reduction. The existing dedicated event kernels, real weighted finite-smoothness certificates, weak-stage-order responses and stiff/geometry holdouts establish particular mechanisms, not a universal extra scalar that aggregates them.

5. **Practical roundoff and the actual method inventory.** Expected direct-Butcher energy remains conditional on convention, format and problem scale. Worst-case row/path/relative-coefficient conditioning is mathematically meaningful but distinct from expected or realized error. Additional independent practical order-nine and order-twelve pedigrees, especially matched stability polynomial and comparable conditioning, are more informative now than thousands of parametric or initial-state variants. Higher-dimensional global and multiscale applications and native solver conventions remain unevenly represented. The newest structural census has 270 conservative signatures under its explicit structural rules, not 270 independently sampled scientific mechanisms. It is not a probability sample of numerical practice.

The empirical result therefore supports a small **transparent scorecard**, not a complete low-dimensional universal theory of RK accuracy. It is better to keep the signed data and offer the appropriate contextual certificate than to add more fitted scalar weights.

## Reproduction

`python revalidate.py --repo <absolute research directory> --expected expected.json --out analysis.json.gz` regenerates the complete compact statistical artifact, including every candidate's per-order/source, held-domain/family deletion, double-cold-start, sensitivity and complementarity result. The expected receipt pins all input files and the canonical raw SHA-256. Python 3.12.16 and NumPy 2.3.5, with one BLAS thread, were used. `--verbose` prints the full detailed summary. The separately published latest compact summaries are read as-is and pinned; the newest sealed diffusion/kinetic/game result is cited as additional evidence, not silently merged into raw pairs. No numerical RHS or ODE integration is run. No new application census entry, Lean theorem or stage-count result is claimed.
