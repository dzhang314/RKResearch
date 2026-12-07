# Does the first-three-grade coefficient-leakage predictor transfer?

**Result.** No universal improvement over the first failed grade. On an older, source-disjoint 74-model local archive, the leading realized coefficient residual already explains almost all pairwise magnitude variation and the next two grades make little difference. On the separate fixed-RHS-work endpoint archive, which includes higher-order methods with much smaller leading residuals, keeping grades one through three gives a substantial improvement. This supports retaining the actual precision-dependent residual **spectrum** and evaluating the relevant grades at the step in question, not replacing the existing scorecard with another universal number.

This is a frozen, read-only reanalysis of prior local-increment and endpoint errors. No ODE solve has been repeated; there are no new ODE or method counts. The design is recorded in [DESIGN.md](DESIGN.md).

## 1. Three grades require only four elementary weights

Use the exactly converted coefficients \(\widehat A,\widehat{\mathbf b}\) at the actual binary precision, with \(\widehat{\mathbf c}=\widehat A\mathbf1\). For a method whose exact order is at least three, the first three grades of coefficient-conversion error have conventional signed elementary-differential coefficients
\[
\begin{aligned}
d_1 &\coloneqq \widehat{\mathbf b}^{\mathsf T}\!\mathbf1-1,\\
d_2 &\coloneqq \widehat{\mathbf b}^{\mathsf T}\!\widehat{\mathbf c}-1/2,\\
d_{3,1}&\coloneqq \widehat{\mathbf b}^{\mathsf T}\!\widehat A\widehat{\mathbf c}-1/6,\\
d_{3,2}&\coloneqq \big(\widehat{\mathbf b}^{\mathsf T}\!\widehat{\mathbf c}^{\odot2}-1/3\big)/2 .
\end{aligned}
\tag{1}
\]
These capture exactly the rounded consistency, second-order chain, third-order chain and third-order bush residuals. For the four trees, \(t!\sigma(t)=|t|!\). Consequently the conventional and relative residuals differ by the grade factorial alone. Every exact tableau here has order at least four and the rounded first failed grade \(k\) is at most three.

At an actual step \(h>0\), compare the leading grade maximum and the three simple norms of the step-scaled vector,
\[
\begin{aligned}
S_{\mathrm{lead}}&\coloneqq h^k\max_{j:\,|t_j|=k}|d_j|,\\
\mathbf s(h)&\coloneqq (h d_1,\ h^2 d_2,\ h^3 d_{3,1},\ h^3 d_{3,2})^{\mathsf T}.
\end{aligned}
\tag{2}
\]
The leading grade score corresponds to the earlier actual \(D_q\) after multiplying by \(h^k2^{-q}\). The \(\ell^\infty\) norm in (2) is the earlier three-grade maximum; the \(\ell^1,\ell^2\) comparisons test whether changing that norm helps without adding fitted terms. These are contextual magnitude diagnostics, not a universal order-condition error norm or actual error bound. In particular, elementary differentials can differ greatly across grades and problems and their signed contributions can cancel.

Score evaluation uses exact rational arithmetic, with Arb enclosures for square roots. Comparisons are within the same intended classical order and between different constructor families from the conservative existing [scorecard revalidation](../erk-accuracy-scorecard-revalidation) grouping. For example, the Dormand formulas and the Verner/DVERK lineage are grouped more broadly than their original labels. Weight domains/subtypes/declared structure/model/order/family pairs and repeated observations hierarchically as in that revalidation packet. No slopes or offsets are learned. Log-ratio skill uses an equal-predicted-errors baseline,
\[
1-\frac{\sum w(\log_2(E_a/E_b)-\log_2(S_a/S_b))^2}
         {\sum w\log_2^2(E_a/E_b)} .
\]
Rank concordance is reported separately. This is a finite-corpus comparison, not a claim about PCA variance, a population of ODEs, or a whole-step total error.

## 2. Held-out archive of local coefficient-conversion increment errors

The original [application atlas](../erk-accuracy-measures-application-atlas) and [Earth/spatial expansion](../erk-accuracy-measures-earth-applications) provide median local coefficient-channel errors across two related states and two steps, \(H,H/2\). Their 74 retained formulations (48 atlas, 16 Earth, 10 spatial) have no declared model or structure ID overlap with the previous 15-model detailed discovery dataset. They are an existing reserve of measurements, not 74 newly added or independent randomly sampled mechanisms. The comparison excludes the original declared aliases and methods outside the common exact inventory (no duplicate initial-state or mesh credit).

Eighteen published rational p5--8 tableaux match the original literal source tables exactly. We verify their order/family metadata as applicable, all four intended elementary weights, all 2,373 coefficient slots rounded at 11,24,53 bits, and the 54 exact first failed-grade amplitudes against the independently archived format metadata. For each method/format, the score compared to the median increment error is the median across the same four observations of the step-dependent score, which equals the arithmetic mean of its values at \(H,H/2\). No ODE stage or differential is evaluated.

The 3,996 retained method cells yield 10,878 same-order different-family pairs, all positive and with non-tied observed ranks. Of these, 7,178 share their first failed grade. All predictor rankings are exact or interval-resolved, with exact predictor ties receiving half credit.

| Predictor | All pairs skill / rank | Same-leading-grade skill / rank |
|---|---:|---:|
| First failed grade | .93379 / .97818 | .96573 / .97748 |
| Three-grade max | .93337 / .97874 | .96487 / .97823 |
| Three-grade L1 | .92309 / .97758 | .94588 / .97679 |
| Three-grade L2 | .93262 / .97916 | .96360 / .97940 |

The previous 15-model study obtained a large .86442 to .96288 improvement on its same-leading-grade comparison; that improvement **does not transfer to this archive**. Source and precision stratification:

| Same-leading-grade subset | Leading skill | Max-3 skill |
|---|---:|---:|
| Atlas | .96222 | .96341 |
| Earth | .97011 | .96468 |
| Spatial | .95870 | .95790 |
| q=11 | .97568 | .97700 |
| q=24 | .95171 | .94763 |
| q=53 | .94635 | .94461 |

Removing any whole broad domain leaves leading skill in [.96405,.97188] and max-3 skill in [.96319,.97073]. Removing any constructor family leaves [.94886,.98350] and [.95055,.98358], respectively. There is little to separate them.

The absence of improvement has a simple diagnostic: in only 134 of the 3,996 method cells does a later grade dominate the leading grade at either of the two steps; in only 18 does it dominate at both. The broad panel consists entirely of the previously published p5--8 rational formulas and its steps mostly give negligible later-grade terms. The leading rounded consistency/second-order defect is already enough for this local magnitude comparison. This does not show that later grades are always negligible.

## 3. Endpoint transfer at fixed RHS work

The independent [fixed-work archive](../erk-accuracy-fixed-rhs-work) supplies nine existing ODE formulations and explicit RK trajectories with separately tracked truncation, grid, coefficient conversion, input conversion and native arithmetic. Its original 16 state workloads are kept nested within the nine formulations and two source blocks; there is some overlap with both local corpora, so this is a transfer across workload/horizon, not a new source count. Of thirty literal method entries, twenty-six match the present exact ordinary inventory, with identical literal tableau hashes and intended order. The four unmatched RKResearch order-eleven/twelve constructions and their related controls are excluded, not guessed. The 5,898 exact rounding-slot endpoint checks verify the same stored coefficients at q24/53; all first failed grades and amplitudes match the archived fixed-work metadata.

For each successful trajectory with precisely \(N\) steps of stored step size \(\widehat h\), the contextual diagnostic is \(N\) times the score in (2) at \(\widehat h\). This is the simplest coherent-accumulation scale, **not** a proof that local errors add unsigned or that the tangent flow is the identity. The target is only the stored-versus-intended tableau coefficient endpoint difference at the *same stored step and initial state*, not grid, truncation, or total error. The retained 2,496 method cells all completed every telescoping channel; they give 3,168 positive same-order different-family pairs, with 2,640 sharing the first failed grade.

| Predictor | All pairs skill / rank | Same-leading-grade skill / rank |
|---|---:|---:|
| First failed grade | .97559 / .91380 | .86926 / .89430 |
| Three-grade maximum | .99111 / .93030 | .97716 / .92307 |
| Three-grade L1 | .99170 / .92925 | .98024 / .92187 |
| Three-grade L2 | .99194 / .92925 | .97933 / .92187 |

Unlike the order-p5--8 local panel, the first three grades predict a substantial increment not captured by the first failed grade. There are 150 method cells where a later grade dominates at the actual stored step. The all-pair gain is strongest at coarse work budget 64 (.94221 to .98744), and much smaller at budget 1024 (.99252 to .99375). This is the expected step-size dependence of higher-grade conversion leakage. The two source-block same-grade skills are geometric/continuum .93510 to .99326, native polynomial .79640 to .95934.

| Same-grade classical order | Positive pairs | Leading skill | Max-3 skill |
|---|---:|---:|---:|
| 5 | 432 | .98925 | .98925 |
| 6 | 384 | .99381 | .99381 |
| 7 | 288 | .91424 | .98864 |
| 8 | 288 | .98780 | .98780 |
| 9 | 96 | .76124 | .91723 |
| 10 | 960 | .92878 | .92878 |
| 12 | 192 | .21113 | .87859 |

Both fourth-order methods' first failed grades differ, so they appear only in the all-pair comparison. No matched p11 method is retained. These small high-order method families are not hundreds of independent comparisons; paired regimes/families are balanced. The same-leading-grade max-3 skill remains [.97456,.98430] when removing any whole domain and [.93631,.98265] after removing any entire constructor family. The corresponding leading-grade ranges are [.86067,.89382] and [.71636,.89786]. Neither static coefficient spectrum nor this unsigned propagation diagnostic predicts the full endpoint error when arithmetic and truncation dominate.

## Conclusion

Retain the exact, signed precision-specific low-grade coefficient-conversion spectrum. It takes only row sums and two further matrix-vector products, and cheaply detects regimes where the first failed grade is a tiny accident of rounding rather than the dominant defect at the actual step. The established leading defect remains an adequate lightweight diagnostic in many small-step ordinary RK comparisons. No new universal default scalar or learned aggregate is proposed. For demanding problem-dependent comparisons, use the signed elementary-differential contraction and error propagation; see the existing signed local and global certificate packets.

## Reproduce

The script uses only previous repository data, including exact table sources, archived target errors and source metadata. It calculates no ODE state, reference solution or tableau update. All needed file hashes are pinned in expected.json. The normal replay regenerates and checks the deterministic JSON without retaining bulk output. Optional --out / --verbose permit inspection. Python 3.12.16, python-flint 0.9.0, gmpy2 2.3.2 and NumPy 2.3.5.

    bash reproduce.sh

Independent fresh-process replay PASS: 57137 raw bytes, SHA-256 7c5de51313446f0154dc7b97dba8d06b407f7acaa0a7b3990b291d9b05f32d4f.
