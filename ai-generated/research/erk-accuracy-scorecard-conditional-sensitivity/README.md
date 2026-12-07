# Conditional relevance of coefficient and arithmetic conditioning

This is a secondary, cross-family reanalysis of the existing [scorecard revalidation](../erk-accuracy-scorecard-revalidation/README.md), not a new application sample. Its purpose is to ask whether a conditioning measure supplies information **after** the existing score and its scale have been accounted for.

**Conclusion.** The broad weight of evidence still supports distinct truncation, coefficient conversion and direct-arithmetic channels. Restricting coefficient-error ratios to equal leading leakage grades, a scalar perturbation norm improves predictions for some of the later, cancellation-prone higher-order methods, but this gain does not transport reliably to the broad earlier panel or the nonnegative-weight subset. A separate output-weight Euclidean norm improves state-ensemble arithmetic RMS prediction, especially with actual RHS arithmetic, but is much less useful for individually realized errors. None of these results warrants another universal default score or a fitted aggregate.

## 1. Exact coefficient conversion and leading ties

For a tableau of exact order at least four, let `A_q,b_q` be its independently stored binary coefficients at significand precision q and let \(u=2^{-q}\). The known-format conventional residual magnitudes are

\[
 D_k(q)\coloneqq u^{-1}\max_{|t|=k}
 \left|\frac{\mathbf b_q^T\!\boldsymbol\Phi_t(A_q)-1/t!}{\sigma(t)}\right|,
 \qquad 1\le k\le4.\tag{1}
\]

The first nonzero grade, and its magnitude Dq, are the prior leakage diagnostic. The factor u cancels in comparisons at fixed q. All finite stored coefficients are dyadic, so the grade-three chain condition with target 1/6 cannot hold exactly. At grades one and two the only residual is the chain residual. For every one of the 51 distinct tableau representations and q in {11,24,53}, the replay calculates the exact rational signed residuals through grade four and verifies the prior leading grade and magnitude. Of 153 formats, 137 first fail at grade one, 13 at grade two, and three at grade three. No ODE solves are required.

For a scalar linear problem, consider the polynomial difference between the stored and intended tableaux,

\[
 \Delta R(z)\coloneqq R_q(z)-R(z).\tag{2}
\]

This is **coefficient conversion only**: both one-step polynomials are evaluated exactly, with no arithmetic rounding and no truncation difference relative to the intended polynomial. Suppose two methods have the same first nonzero leakage grade k, with scaled chain coefficients

\[
 u^{-1}\Delta R_j(z)=z^k(\alpha_j+\beta_jz+O(z^2)),\qquad j=1,2.\tag{3}
\]

If \(|\alpha_1|=|\alpha_2|>0\), then

\[
 u^{-2}z^{-2k}\bigl(|\Delta R_1(z)|^2-|\Delta R_2(z)|^2\bigr)
 =2(\alpha_1\beta_1-\alpha_2\beta_2)z+O(z^2).\tag{4}
\]

Thus a nonzero coefficient on the right forces opposite rankings for sufficiently small positive and negative real z. The replay finds 61 such distinct same-order/different-family format pairs with common first grade one or two. For example, at q11:

| Exact order-five formula | \(\alpha\) | \(\beta\) |
|---|---:|---:|
| Butcher 5 | −1/2 | −4733/16384 |
| Dormand–Prince 65(5) | −1/2 | 16887/32768 |

Both have nonnegative output weights. The coefficient in (4) is exactly \(26353/32768\). The absolute second coefficient cannot resolve the leading tie in a universally correct way.

The obstruction is also present **entirely on the negative real axis at stable arguments**. Among 30 tables with exact rational intended coefficients, the replay evaluates the intended and rounded stability polynomials at ten negative dyadic arguments, retaining only pairs for which all four absolute values are at most one. Nine exact equal-leading pairs reverse rank between two such arguments. In particular, binary64 conversion (q53) of Dormand–Prince 65(5) and Verner 65(5) gives leading scaled magnitude 1/8 for both. Both have nonnegative output weights. The exact leakage error ratio, first divided by second, satisfies

| Stable real argument | Ratio (decimal display of exact rational comparison) |
|---|---:|
| −1/1024 | 0.9990798573 |
| −2 | 8.8007399760 |

The rational replay checks the strict inequalities and stability at both points. This is a direct obstruction to **any** fixed strict ordering of these two tables by scalar coefficient conversion error across step sizes, even on stable scalar decay problems. These are mathematical controls, not added application counts or evidence about deterministic arithmetic roundoff.

The same distinction applies to smooth nonlinear problems. If the stored-minus-intended local step is \(h^k\mathbf v+h^{k+1}\mathbf w+O(h^{k+2})\) with \(\mathbf v\ne\mathbf0\), its Euclidean norm is

\[
 h^k\|\mathbf v\|_2+
 h^{k+1}\frac{\langle\mathbf v,\mathbf w\rangle}{\|\mathbf v\|_2}
 +O(h^{k+2})\qquad(h>0).\tag{5}
\]

When leading magnitudes tie, the signed direction of the next error matters, not just its absolute residual norm. This explains why the next-grade maximum is a useful diagnostic but not a universal tie-break.

## 2. Conditional rather than marginal relevance

The input archive, family and structural equivalence labels, exclusions and nested weighting are identical to the primary revalidation. Three protocols remain separate:

- Broad local median errors on 74 formulations, ordinary p5–8 methods, across 19 declared domains.
- Later matched local errors on 15 formulations and the enlarged exact method catalog (51 unique literal tableaux after the RK4 alias removal), across 15 domains.
- State-ensemble RMS increment arithmetic on 43 existing formulations, with full RHS arithmetic and the once-rounded ideal RHS tested separately.

These protocols are neither independent application counts nor independent repeated observations of every pair. The replay uses only positive error pairs within the same order, context and format, across different constructor families. For coefficient error magnitude the leading leakage grade must also agree. For each pair let y be the observed log2 error ratio and x the fixed base score ratio (log2 Dq or log2 K0). Let z be a candidate score log ratio. Compare the two homogeneous regressions

\[
 x+\beta z\quad\text{against }x,\qquad
 \alpha x+\beta z\quad\text{against }\alpha x,
 \qquad \alpha,\beta\ge0.\tag{6}
\]

(The last condition prevents greater conditioning from predicting a smaller error.) The second comparison is essential: simple rescaling of the original predictor must not be counted as evidence of a new independent direction. Pair reversal negates all three log ratios, so an intercept would be unnatural. Coefficients are fitted by the closed-form one/two-variable nonnegative least-squares solution over the training-group weighted moments; no selection, ridge or hidden test tuning is used. They are diagnostic fitted slopes, not proposed definitions.

Regressions exclude both the held entire application domain (or source and all its declared structural aliases) and the held entire constructor family. The test set consists of the pairs in that held application group involving the held family. Each family-pair leaf first averages its repeated contexts; nested weights balance domain, subtype, structural template, model, order, family pair and source. The aggregate balances held groups, then held families; the two symmetric family directions of a pair are legitimate comparisons but not independent samples. The no-fit skill is one minus weighted prediction SSE divided by weighted squared observed log ratio (equal-errors baseline). Conditional residual improvement is one minus joint-fit SSE divided by one-parameter baseline SSE, on identical held folds. No PCA variance or population coefficient of determination is claimed.

The candidates are the actual rounded \(\|\mathbf b_q\|_1,\|\mathbf b_q\|_2\); raw tableau full-tree first-variation norm Cp; W(1), the absolute path polynomial at one; maximum scalar stability-polynomial first-order coefficient sensitivity D1max; and, in the coefficient channel, K0, the next-grade D(k+1), and the archived maximum conventional coefficient-gradient norm at grade k+1 (Cnext). Their definitions and limitations are in [tree conditioning](../erk-accuracy-tree-conditioning-empirical/README.md), [canonical conditioning](../erk-accuracy-canonical-conditioning-empirical/README.md), and [roundoff energy](../erk-accuracy-measures-roundoff-energy/README.md). The last two candidates use exact grade information and certified gradient enclosures, not a new approximate order search. The archive interval widths are checked before converting to midpoints. K0 is the format-specific small-step arithmetic energy, not an intrinsic exact-method invariant. The regressions compare arithmetic increments, not the separately rounded state update.

## 3. Results: coefficient conversion

On the 7,178 broad and 53,825 later equal-leading-grade positive pairs the primary held-domain+family results are:

| Conditional second score | Broad change in calibrated residual SSE | Later change in calibrated residual SSE |
|---|---:|---:|
| Cp | −0.37% | +30.61% |
| W(1) | −0.36% | +34.82% |
| D1max | −0.34% | +35.91% |
| \(\|\mathbf b_q\|_1\) | −2.09% | +25.95% |
| \(\|\mathbf b_q\|_2\) | −1.26% | +25.94% |
| K0 | −0.44% | +35.10% |
| Cnext | −0.35% | +35.89% |
| D(k+1) | −5.04% | +23.41% |

Positive numbers are reductions, negative numbers deterioration. In the later protocol D1max changes calibrated base skill .86132 to .91111; the source+family holdout reduces residual SSE 35.29%, and omitting exact-nearby reconstructions gives 37.41% reduction. The effect survives an additional held-order exclusion (43.03%, equal order first). All three formats support some local effect (29.4%, 34.3%, 36.3%).

But the gain is not general. In within-order held-family/domain analyses D1max gives −0.22% at p5, +33.21% at p6, +29.31% at p7, +14.91% at p8, −0.11% at p10 and +45.01% at p12; the last is only fifteen eligible folds, and p9 has insufficient independent training families. In the broad panel p5 and p6 deteriorate. Among the 25,175 later pairs with nonnegative weights the largest gain of any tested candidate is only 0.54% (Cp); D1max is essentially neutral. In the 24,365 later factor-two base near-tie pairs, the next-grade D(k+1) gives 8.79% residual reduction, but only 39.1% of held folds improve; its broad source+family effect is negative.

Protocol transfer makes the limitation clearer. Train on one archived protocol while excluding the target domain/family and declared structural/model matches, test on the other. For D1max the broad-to-later residual reduction is just 0.76%; the later-to-broad correction deteriorates 6.47%. Restrict to common orders {5,6,7,8}: the latter correction improves its *transported calibrated* baseline by 31.91%, yet the resulting absolute skill .91747 remains substantially below the **unfitted** leading defect skill .95868. Different local aggregation and model regimes can matter, so this is transport evidence, not a new random prospective study.

Exact leading ties occur in 1,036 broad and 5,725 later comparisons (all target-positive and informative). The next-grade-lex rank concordances are .6080 and .6189; Cp gives .6166 and .6437. Using later lex only on exact leading ties increases the total same-grade leading rank from .97748 to .97946, and from .92023 to .92355. This small aggregate gain is consistent with the sign obstruction (4)–(5); it does not establish the tie-break.

Conclusion: a larger perturbation norm can flag finite-step leakage risk not fully represented by the leading grade in cancellation-prone tableaux. Retain that risk diagnostic. Do not add a fitted universal correction to the exact known-format leakage column.

## 4. Results: direct-arithmetic increments

The primary held-domain+family conditional residual reductions for \(\|\mathbf b_q\|_2\) are:

| Protocol | Base calibrated skill | Joint calibrated skill | Residual reduction |
|---|---:|---:|---:|
| Broad medians | .43866 | .45035 | +2.08% |
| Later matched native RHS | .87335 | .86407 | −7.33% |
| Later matched once-rounded RHS | .86546 | .85753 | −5.90% |
| State-ensemble RMS, native RHS | .86689 | .89648 | +22.23% |
| State-ensemble RMS, once-rounded RHS | .85079 | .85605 | +3.52% |

For ensemble RMS, the source+family residual reductions are +22.67% and +5.44%; additional entire-order exclusion gives +20.66% and +6.12%. In the nonnegative-weight ensemble subset they are +45.29% and +26.15% for held-domain/family, changing calibrated skill −.06174 to .41909 (native) and .23846 to .43758 (once-rounded). This is a genuine diagnostic distinction, but it is a narrowly specified expectation over states. Even here the once-rounded q11 subset worsens by 5.25%; the native q11 gain is only 7.17%, compared with 32.25%/29.47% for q24/q53.

Raw Cp, W(1) and D1max add almost no held-out information after ordinary K0 slope calibration. In the later native protocol the largest residual reduction is just 0.16% (D1max). Without slope calibration these same scores appear to give reductions around 20–25%; much of that apparent usefulness was ordinary calibration of the original score. Nonnegative-weight **actual individual** increments remain difficult to rank: later base K0 calibrated skill .00266, K0 plus weight Euclidean norm .01713; broad negative or nearly zero skill. Source/family holdouts also confirm the limited practical gain. Protocol transfer from broad medians to later matched increments worsens calibrated residual SSE by 19.15% when adding the weight norm; later-to-broad gives no meaningful gain. No general correction has been established.

The physics suggests why a weight norm can matter to distributions without being a new independent default. The earlier small-step energy decomposes into the output accumulation term, the stage-addition term multiplying the Jacobian and state scale, and the slope evaluation/storage term multiplying the squared weight norm. Actual RHS arithmetic can have a very different variance from once-rounded RHS values. K0 already includes the latter idealized term; a fitted extra power of the weight norm is not a clean universal correction, and the empirical native/oracle discrepancy shows why the problem and implementation matter. Positive exact weights have \(\|\mathbf b\|_1=1\); tiny rounding deviations of this constant produce unstable enormous fitted exponents, another reason not to treat that fitted slope as an intrinsic measure.

## 5. Replay

The script reuses the importable loader of the primary revalidation and pins its exact source/expected receipt as well as archive inputs. It verifies all 153 leading profiles and the nine finite stable-decay rank reversals by exact rational arithmetic, then independently computes the conditional statistics, including frozen near-tie/positive-weight subsets and secondary order, format, exact-nearby and cross-protocol sensitivity checks. Labeling and support of all folds, candidate slopes, residual improvements, and exact witness rationals are retained in an optionally generated raw receipt; only its expected SHA256 is committed. Fitted statistics use floating arithmetic (Python 3.12, NumPy 2.3.5, one BLAS thread); exact polynomial checks use Fraction. There is no new ODE integration, compiler task or Lean-native theorem claim.

Run `bash reproduce.sh /path/to/RKResearch/ai-generated/research`. The design notes distinguish the original frozen comparisons from the subsequent robustness and mathematical controls.
