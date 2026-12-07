# Fixed-work precision transfer and accuracy-scorecard synthesis

**Recommendation.** The parsimonious intrinsic/reference-test scorecard has stabilized. Retain the signed principal rooted-tree residual vector and its relative maximum, the separate linear order/chain defect, actual format-specific signed coefficient residuals (show the first failed grade and retain the first three grades when available), and an explicitly implementation-conditioned arithmetic diagnostic. Keep the four agreed stability geometry measures on the intended exact polynomial. There is still no reliable single scalar predictor of actual stored endpoint accuracy, and no evidence for another static norm as a separate default.

The new experiment below explains why: even when we predict the isolated coefficient-conversion channel extremely well, total endpoint accuracy at fixed work is often determined by arithmetic execution whose phase variation the static arithmetic scores cannot predict. No new ODE simulations or census entries.

## 1. New independent-work-protocol comparison

Reuse the [fixed-work endpoint archive](../erk-accuracy-fixed-rhs-work), the same 26 literal exact ordinary methods from the previous [three-grade validation](../erk-accuracy-three-grade-residual-validation), nine existing mechanisms, 16 nested state workloads, budgets 64/256/1024, and binary precisions 24/53. Exclude the four nonmatching internal RKResearch constructions rather than presume their stored coefficients. Every included literal tableau hash, intended order and exact first failed residual matches the frozen metadata. There are 2,496 retained method/work cells, 3,168 same-order different-constructor pairs within precision, and 1,248 matched same-method/state/work comparisons between q24 and q53.

For each method's actual number \(N\) of steps, nominal step \(h\), rounded stored step \(\widehat h\), and \(u=2^{-q}\), reuse the previously selected truncation and coefficient scales:
\[
T_0\coloneqq N h^{p+1}D_\infty,\qquad
L_0\coloneqq Nu\widehat h^k D_q,\qquad
M_0\coloneqq Nu\max_{|t|\le3}\widehat h^{|t|}|d_t(q)|,
\tag{1}
\]
where \(d_t(q)\) and \(D_q\) have the earlier scorecard's convention (actual conventional coefficient-conversion difference divided by \(u\)), and \(k\le3\) is the first nonzero grade on this inventory. These are coherent-accumulation scales, not absolute error estimates on an arbitrary field. The step dependence of \(M_0\) makes it contextual rather than a new intrinsic scalar.

Compare four simple arithmetic scales, without changing any prior intrinsic definition. Two use the existing direct-Butcher small-step increment energy \(K_0\); two use the physical initial-state RMS \(\|\mathbf y_0\|_{\rm RMS}\), which is known from the archived initial coordinates:
\[
\begin{array}{ll}
A_{\rm inc}=Nu\widehat h K_0,&A_{\rm ind}=\sqrt N\,u\widehat h K_0,\\
A_{\rm state}=\sqrt N\,u\|\mathbf y_0\|_{\rm RMS},&
A_{\rm coh}=Nu\|\mathbf y_0\|_{\rm RMS}.
\end{array}
\tag{2}
\]
These distinguish coherent growth from independent state-update noise; none asserts deterministic RNE will behave as either model. The exact elapsed-time defect for stored steps is \(G_0=|N\widehat h-Nh|\). Grid conversion was separated experimentally from both coefficient and input conversion.

For each of these fixed predictors, compare weighted log-error ratios within the same intended order/state/work/format. The baseline predicts equal error magnitudes. For the precision transfer only, compare
\[
\log_2(E_{24}/E_{53})-29
\]
with the corresponding predicted ratio minus 29. The baseline there is the trivial \(u\) scaling, not equal raw errors. The rank in that comparison is sign concordance *after removing that factor*, not whether the 53-bit solve has smaller raw error. Binary scaling by \(2^{29}\) is performed before rank comparison so mathematically tied state-update scaling is not given spurious directional credit from cancellation of logarithms. Positive common support only, no pseudocounts.

### Single-channel results (no fit)

| Channel predictor | Within-format log skill / rank | Normalized cross-precision skill / rank |
|---|---:|---:|
| Relative truncation \(T_0\) | .72293 / .79420 | Same intended map; trivial |
| Leading actual coefficient \(L_0\) | .97559 / .91337 | .93160 / .77400 |
| Actual first-three-grade maximum \(M_0\) | **.99111 / .92986** | **.97498 / .80525** |
| Coherent increment \(A_{\rm inc}\) | −1.69449 / .52797 | ~0 / .50046 |
| Independent increment \(A_{\rm ind}\) | −1.68794 / .51886 | ~0 / .50046 |
| State-update \(A_{\rm state}\) | .02841 / .53774 | 0 / .50000 |
| Coherent state-update \(A_{\rm coh}\) | .04486 / .53774 | 0 / .50000 |
| Elapsed grid defect \(G_0\) | ≈1 / .85017 | ≈1 / .98571 |

All coefficient and arithmetic comparisons are positive. The elapsed defect is exactly zero in 832 of the 2,496 cells and agrees exactly with the observed grid channel's zero classification. The grid positive comparisons include 1,952 within-format and 832 cross-precision pairs; the displayed skills round to one, not an exact theorem that grid errors are proportional to elapsed-time defects on all problems.

The first-three actual residuals contain real precision-dependent information about *coefficient* conversion, even after removing the factor \(2^{29}\). In contrast, none of the four arithmetic scales captures normalized precision-phase variation. Counting the actual state updates avoids the grossly inappropriate increment-only magnitude ratios but gets close to the equal-error baseline, not a useful universal endpoint arithmetic ranking.

### Total endpoint prediction using the same separated channels

Test root-sum-square (RSS) combinations merely as diagnostics. In the no-fit comparison even the best three-channel state-update combination has negative skill (−.0310). For a more favorable test, fit one multiplicative log scale per channel and intended order, using **only the actual corresponding channel** on training data, with a pooled fallback when the order has no training support. Nothing is fitted to the total error. The test excludes the entire held domain or source, its declared related structures and the held constructor family from training, following the earlier joint-total design. There are 136 domain-family folds over eight domains and 34 source-family folds over two source blocks, with matched orientations weighted hierarchically. A within-format pair is tested in two roles, not two independent examples; a cross-precision pair is within one family.

| Calibrated diagnostic (within format) | Held domain + family skill / rank | Held source + family skill / rank |
|---|---:|---:|
| \(T_0,L_0,A_{\rm inc}\) | −.51293 / .57037 | −.35024 / .56653 |
| \(T_0,M_0,A_{\rm inc}\) | −.52135 / .57024 | −.35839 / .56719 |
| \(T_0,L_0,A_{\rm state}\) | .35810 / .57684 | .23189 / .57699 |
| \(T_0,M_0,A_{\rm state}\) | **.47266 / .57942** | **.34515 / .58399** |
| Previous row + predicted elapsed grid | .47266 / .57946 | .34522 / .58362 |
| Previous three channels + observed grid/input oracle | .47030 / .58031 | .34728 / .58464 |
| All five **observed** channels, RSS oracle | .97708 / .89986 | .97809 / .89992 |

The improvement from first-three-grade leakage only helps when the arithmetic proxy no longer dominates with poorly predicted increment magnitude. The state-update diagnostic nevertheless remains weak, especially as a ranking predictor. Neither additional elapsed-time leakage nor observing grid/input magnitudes materially resolves the limitation. The oracle is much stronger because it has observed the actual errors: it is not an available intrinsic predictor.

In normalized cross-precision total prediction (same method and work, remove the trivial factor \(2^{29}\)), the \(T_0,M_0,A_{\rm state}\) calibrated skill is .63807 (held domain) and .44266 (held source), with sign concordance .593 and .599. It is .68020 at budget 64, .53840 at 256, and only .14737 at 1024 under the held-domain weighting. The coarse gains arise when non-roundoff terms change between precisions; once arithmetic controls the finer work, normalized phase remains largely unpredictable. Observed five-channel RSS oracle skill is .99690/.99722. This does not warrant a weighted total-error index for RK tableaux.

## 2. Consolidated evidence and final scorecard recommendation

These are the strongest completed *distinct estimands*, not independent replications to add into a sample count. A “skill” is weighted positive paired log-ratio skill against the indicated baseline; PCA fractions and exact bounds are different quantities.

| Question / descriptor | Independent evidence to retain | What it does **not** establish |
|---|---|---|
| Generic principal truncation: relative maximum \(D_\infty\); conventional B-series L2 available | On ten published p5 methods and 74 local applications, relative L2/max .809/.806 versus conventional L2 .777. On the broader 51-method later panel, fixed max held-domain+family .803 vs conventional L2 .693; fixed-RHS-work external formulas .723 vs .557. | Neither normalization dominates every order/domain; p9/p12 support is particularly sparse. |
| Signed principal residual vector, separate from norm | For eight p4/s4 equal-R methods and 47 informative formulations, static norm ranks only .525–.545, signed grade-five contraction .971/.986; later signed multigrade contractions on higher-order panels often approach unit skill. | Problem-side elementary differentials and global transport are necessary for near-ties; not another intrinsic unsigned number. |
| Linear order and first chain defect | Constant-autonomous affine subset .9981 no-fit magnitude skill, perfect rank; fixed-work affine moment system .9840. | Nonautonomous/nonlinear equations and the full finite-step spectrum are distinct. |
| Actual signed format-specific coefficient leakage | Broad 74-model same-grade .9657 leading vs .9649 max-3 (no gain); later 15 detailed models .8644→.9629; fixed-work same-grade endpoint .8693→.9772; normalized precision ratio .9316→.9750 in the new study. | Keep the spectrum; max-3 is step-dependent, not a universally superior intrinsic magnitude. Static conditioning cannot replace actual rounding phases. |
| Worst-case relative coefficient conditioning / grouped mantissa | Grouping exact phase identities reduces median cumulative L1 bound to .643 of ordinary, but to .995 of active-binade L1. Adding grouped conditioning after actual leading residual gives held skill .863/.866, no gain over ordinary L2 .870. Exact 3/8 example has zero first derivative but leakage \(u^2/8\). | A sharper bound need not predict actual deterministic leakage; no new score. |
| Reference-test arithmetic \(K_0\), with declared direct-Butcher operations | State-ensemble increment RMS held .847; later native increment skill .852; positive-weight realized-increment subset nearly zero. Here fixed-work endpoint coherent increment −1.694, state-update alternatives near baseline, all normalized q-phase skills ~0. | No static reference-energy norm accurately ranks arbitrary stored endpoint rounding errors. |
| Actual contextual arithmetic estimation | Sealed explicit polynomial paired q+16 estimator: 1,632 existing paths, all 544 same-order ranks, all 1,632 discrepancies certified ≤1%; analytic primary 1,152 paths, all 384 ranks and all ≤1%. Implicit one-RHS q+16 estimator: 1,152 paths, 1,119 ≤1%, all ≤10%; posterior interval certificate covers all 11,520 steps. | These use actual native stages/clock/residual data; extra precision and verification work, not equal-cost or intrinsic scores. Target is exact stored map, not true-flow total. |
| Agreed four intended stability geometry measures | In 51-tableau format study positive intended imaginary reach collapses to zero for 13 of 31 at q53, 12 at q113; two catastrophic endpoint failures both caught by frozen scalar guard, but q24 losses can be negligible. New exact 6/8-stage ordinary-order-two RNE counterexamples give nonconvergent negative/imaginary/half-disk reaches even preserving all paid order-two conditions; tangent reach continuous. | Intended exact geometry and stored-format contextual stability margin are distinct. No universal rejection based on isolated tiny boundary crossings. |
| Total error | Same-grid joint held domain/family previously .707 calibrated; fixed-work here .473 best state/leakage diagnostic, observed magnitudes oracle .977. | A small intrinsic scorecard captures distinct mechanisms, not all realized endpoint variation. |

The prior factor analysis on 64 application profiles gave three-component compression of 80.5% standardized rank variation and 89.7% standardized log variation. Its blocked permutation tests supported fewer clearly independent components, and the matrix-completion skill used other observations of the methods/models. These were **not** predictive variance fractions of the intrinsic scorecard. The separate held-family/domain and per-channel comparisons above are the relevant prediction evidence.

### Smallest recommended reporting ensemble

1. **Generic exact-arithmetic truncation:** the signed principal residual vector, summarized by the maximum relative discrepancy; optionally the conventional principal B-series norm for standard literature comparison.
2. **Linear truncation:** linear order and its first nonzero chain defect (the stability polynomial contains all the data).
3. **Coefficient storage:** at each declared precision, the actual signed elementary-weight residuals at the first few grades and first failed grade/magnitude. Evaluate additional grades when earlier ones vanish or the step is not asymptotic. No static replacement for precision-specific coefficients.
4. **Arithmetic conditioning:** the declared small-step direct-Butcher test energy, with its components and clear implementation assumptions. Treat it as a screening diagnostic, not a universally reliable final-state error score.

Keep the four already agreed absolute-stability geometry numbers alongside these, computed for the intended exact mathematical tableau. Check the actual stored polynomial against relevant spectra if precision/conditioning makes stability loss plausible. Retain worst-case conditioning polynomials or sensitivity bounds as diagnostic mathematical data, not extra default empirical accuracy columns.

**The static scorecard has stabilized; the unresolved dimension is not another unsigned principal norm.** Improving prediction in the practical cancellation, stiff, nonlinear, work-limited or near-equal-method regimes calls for problem-conditioned signed error evaluation, actual execution models or certified cumulative residual propagation, while keeping the exact-truncation, coefficient, input/grid, and arithmetic channels distinct. This is consistent with the objective of mathematical economy and avoids overfitting another index to a reused application panel.

## Reproduction

The new analysis reads existing table/model/error archives only. It imports the exact four-weight helper from the three-grade residual-validation sibling, pins its actual bytes, and makes no ODE evaluation or method reconstruction beyond the low-grade coefficient weights. Input and deterministic raw output hashes are in expected.json. Python 3.12.16, NumPy 2.3.5, gmpy2 2.3.2, python-flint 0.9.0.

    bash reproduce.sh

Independent fresh-process expected replay PASS: 84,165 raw bytes, SHA-256 a6a0cc83e6af76dccbaeae37b3b790602119d572fabaf0591e43d6ca403922f2.
