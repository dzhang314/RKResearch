# Exact Feagin reconstruction and high-order accuracy holdout

This packet reconstructs two high-order explicit RK formulas from Feagin's m-symmetry construction, with different levels of author identification. It adds a substantially independent construction pedigree to the existing exact high-order accuracy panel. It neither improves a minimum-stage bound nor claims a new order-twelve tableau.

| Formula | Order | Stages | Exact coefficient description | Source comparison |
|---|---:|---:|---|---|
| Feagin10 | 10 | 17 | 16-dimensional quadratic algebra; full-rank exact linear system | Reconstructed author's named formula; all coefficient discrepancies below \(4.6\cdot10^{-60}\) |
| Feagin12-nearby | 12 | 25 | 24-dimensional quadratic/cubic algebra; six specified rational free entries | Explicit exact member of the author's family, differing by at most about \(2.136\cdot10^{-13}\) in the largest entry |

Both match the source clocks and output weights at their displayed precision. The twelve-order variant is not represented as exactly the author's unspecified optimized coefficients. These are two outputs from one broad formula pedigree, not two independent author families. Source provenance is in SOURCES.md.

## Reconstruction

All stage indices are zero-based. Let \(x_0,\ldots,x_m\) be the ordered Lobatto nodes for the \(m+1\) point quadrature rule on \([0,1]\). Their algebraic descriptions and cardinal integrals are provided by the preceding He–Huang QD packet. Use these for the noncanceling output weights; the additional matched nodes carry opposite weights.

For order ten, take the six Lobatto nodes in the order used by the published method, interior nodes descending. Fix \(c_1=1/10\), \(c_6=5/6\). Let \(w=1-c_{11}\), \(t=1/6\). The backward clock relations (8.2) yield
\[
c_4=1-\frac{w(4t-3w)}{6t-4w},\qquad
c_2=\frac{1+2c_4}{3},\qquad c_3=c_4+\frac12 .
\]
The forward relation (8.1) makes \(c_5\) the larger root of \(3X^2-4(c_3+c_4)X+6c_3c_4=0\); its next relation gives
\[
c_7=c_8\frac{20c_5c_6-15(c_5+c_6)c_8+12c_8^2}
                {30c_5c_6-20(c_5+c_6)c_8+15c_8^2}.
\]
The four matching pairs are specified in the certificate. Rational free output weights are identified from the decimal chart. These clocks and weights are verified algebraically and by real interval enclosures against the data.

For order twelve, the seven Lobatto nodes are used with the interior nodes ascending. Use \(c_1=1/5,c_5=1,c_8=9/16,c_9=5/6\). Forward/backward identities give \(c_2=5/9,c_3=5/6,c_4=1/3\). The relevant isolated real root for \(c_6\) satisfies
\[
170496000X^3-241301200X^2+109018200X-16029369=0,
\qquad \frac{6718}{10000}<X<\frac{6719}{10000}.
\]
The expression \(c_7=3(740c_6-297)/(20(320c_6-111))\) follows from the third forward identity. The third backward and fourth forward relations give \(c_{10},c_{11}\); see clockweight12 in feagin12.py for the complete explicit expressions. The mixed algebra uses a scaled cubic generator \(170496000c_6\) with monic integral equation, and no additional arbitrary real coefficients are required beyond the six free entries:
\[
\begin{array}{c|c}
(i,j)&a_{ij}\\\hline
(11,9)&210201/79843586\\
(11,10)&109332/34656557\\
(17,9)&13186261/56948547\\
(19,13)&-3843399/10374596\\
(24,14)&-419038321/75784907\\
(24,17)&-292309/2080870
\end{array}
\]
These are exactly the six free-coordinate locations specified in the primary article, section 8.

The finite-decimal source fixture is used to identify the support and exact candidate linear equalities: row moments, backward rows, equal-clock pair moments, copies and signs, clock-cluster sums, and obvious rational values. The coefficients of the resulting linear system are exact algebraic numbers, not approximate data. For order ten, 214 equations in 86 nonzero-entry variables give exact rank 86. For order twelve, 450 equations in 170 variables give exact rank 164. Prescribing the six rational free entries makes the latter system exactly determined. All equalities, row sums and source discrepancies are checked. There is no claim that these are the only possible solutions among all tableaux.

## Exact order verification

- Feagin10: every one of 1,205 rooted-tree conditions through order ten holds as an exact equality. All 1,842 grade-eleven residuals and 4,766 grade-twelve residuals were also computed exactly. Independent primitive-element polynomial arithmetic and a differently organized tree enumeration verified these values. The nonzero chain residual proves exact order ten.
- Feagin12-nearby: the direct sufficient theorem in SYMMETRY-PROOF.md reduces the order proof to a small collection of stage-extension identities, quadrature and backward identities. All required checks are exact in the coefficient algebra; only trees through order nine are needed. This proves all 7,813 order conditions through order twelve, with 373 component and 967 paired extension equalities. This is not a tolerance-based enumeration of order conditions. A separate rigorous Arb 448-bit interval calculation of the 12,486 grade-thirteen raw rooted-tree residuals proves all are nonzero, including a positive chain residual in the interval around 6.593561044965052. Exact order twelve follows. The order verification and the interval magnitude calculation are distinct.
- The same shorter sufficient theorem independently certifies Feagin10 on trees through order seven, with 132 component and 156 paired identities.

The grade-thirteen conventional L2 norm for the exact nearby variant is \(1.3671130805235324\cdot10^{-7}\); the relative max norm is 6.593561044965052. Full magnitude enclosures are in feagin12-interval-scores.json.gz. The scalar stability polynomial is computed exactly in each coefficient algebra; correctly rounded binary fixtures are independently certified in q=11,24,53,113 formats. These are exact arithmetic/rigorous interval certificates in Python, not Lean theorems.

## Independent high-order empirical holdout

Reuse the five independent mathematical mechanisms, six states per mechanism, three dyadic steps, reference enclosures and comparison protocol in erk-accuracy-geometric-continuum-holdout. The structures are continuous nonnormal QR, affine-invariant SPD geodesic, linear-program central path, periodic shallow-water flow and a Vlasov–Poisson phase-space semidiscretization. This extension adds **no new application-mechanism count**. Only two new outputs were run: 180 matched local records, 2,340 MPFR steps (intended 320-bit plus four operations per q for q=11,24,53), zero bad stages and zero unresolved principal/two-grade predictions. The maximum rigorous absolute difference bound between exact algebraic-tableau step and 320-bit step was 2.084e-97. Reference endpoints and earlier Stepanov and QD observations are not duplicated.

For a pair of same-order methods at an identical state and step, let \(y=\log_2(\text{observed error ratio})\), and \(\hat y\) be the log ratio predicted by a score. Report the no-fit magnitude skill explicitly as
\[
1-\frac{\sum w(y-\hat y)^2}{\sum wy^2};
\]
the baseline predicts equal errors. Scores with differing leading grades are ranked lexicographically and only finite equal-grade ratios enter magnitude skill. The rank column is the weighted fraction of correctly ordered pairs (ties receive half credit). Weight entire formula pedigrees and model mechanisms equally, rather than treating states or steps as independent methods. Leave-model-out and leave-pedigree-out summaries are in empirical-summary.json.gz. This is prediction skill, not explained variance after fitting and not PCA variance.

| Truncation descriptor | p10 skill | p10 rank | p12 skill | p12 rank |
|---|---:|---:|---:|---:|
| Conventional L1 | .3601 | .7889 | −.3738 | .4889 |
| Conventional L2 | .0366 | .6111 | −1.3002 | .4889 |
| Conventional max | −.4596 | .6111 | −2.2302 | .4889 |
| Relative L1 | −.4472 | .7222 | −.2687 | .5111 |
| Relative L2 | −.1773 | .7222 | −.0347 | .5111 |
| Relative max | −.1114 | .7222 | −.0118 | .5111 |
| Signed principal contraction | .9947 | 1.0000 | .3677 | .8889 |
| Signed two-grade contraction | .99996 | 1.0000 | .99948 | 1.0000 |

The p10 comparison now contains three genuinely distinct pedigrees (Stepanov10 15-stage, Feagin10 17-stage, HeHuangQD10 22-stage), 270 matched paired rows. The p12 comparison contains two pedigrees (Feagin12-nearby 25-stage and HeHuangQD12 32-stage), 90 paired rows. Signed contractions explicitly depend on the ODE jet and step; their excellent predictive skill does not make them problem-independent tableau scalars. The two-grade prediction is computed by formal Taylor series and equals the signed elementary-differential contraction without enumerating grade-fourteen elementary differentials. In this small p12 panel, the principal term alone is substantially weaker than the two-grade expression. No unsigned norm decisively ranks the p12 pair.

Binary coefficient storage remains a different phenomenon: the exact leading nonzero storage-error grade and conventional magnitude has p10 magnitude skill .9956 and rank .9444, p12 skill .8905 and rank 1.0000. The signed three-grade storage-error prediction is nearly exact in magnitude and rank here. Actual arithmetic is much less reliably ranked by intrinsic conditioning; even a small-step signed-prefix expected-energy proxy has p12 oracle-RNE skill −.3296 and rank .6889. This reinforces the separation of the three channels.

### Matched contrasts

Ratios below are the median of per-mechanism medians (each mechanism six states × three steps), with the numerator named first. At 53 binary significand bits:

| Pair | Intended truncation | Coefficient storage | Arithmetic | Total increment error |
|---|---:|---:|---:|---:|
| Feagin10 / Stepanov10 | 5.671 | 1.994 | 1.176 | 1.231 |
| Feagin10 / QD10 | 2.074 | .667 | 1.002 | .949 |
| Feagin12-nearby / QD12 | .467 | .144 | 1.215 | 1.127 |

The p12 Feagin-family variant has less than half the matched median exact truncation error of QD12, but the actual finite-precision total increment error is slightly larger at q53. Across formats the storage-error ratio for that pair reverses: 4.002 at q11, .297 at q24, .144 at q53. The specific rational choices of its six free parameters may change these finite-format ratios relative to the author's original optimized formula. Absolute coefficient and arithmetic errors here exclude the initial-value input representation and final addition when reported as separately isolated increment errors; the total increment includes input representation. No RHS-cost or accepted-step-cost normalization is implied.

These results support keeping conventional principal residual norms as definitions of a precisely specified mathematical objective, not forecasting application errors universally. The remaining need is a larger number of independently verified p10+ formula pedigrees and trajectory/precision holdouts, not more copies of these same five mechanisms.
