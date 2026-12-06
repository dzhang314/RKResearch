# Exact Hairer, Ono and Curtis high-order RK reconstruction

Four additional exact high-order outputs, from two broad published construction lineages, extend the preceding Feagin and He–Huang QD study. None is a claimed new stage-count improvement.

| Output | Ordinary order | Stages | Scalar linear order | Exact scope |
|---|---:|---:|---:|---|
| Hairer10-nearby | 10 | 17 | 11 | Exact nearby member of Hairer family, two nearby rational clock choices, exact grade-eleven chain condition |
| Ono10 | 10 | 17 | 10 | Reconstructed named author's data to full supplied precision |
| Curtis10 | 10 | 18 | 10 | Reconstructed named author's data to full supplied precision |
| Ono12 | 12 | 25 | 12 | Reconstructed named author's data to full supplied precision |

The exact clock equations, rank certificates, final short-tree order proof and source distinctions appear in [CONSTRUCTION.md](CONSTRUCTION.md) and [SOURCES.md](SOURCES.md). In particular, Curtis's remaining three free entries are solved by an exact rank-three linearization in six monomials. No rounded numerical coefficient is treated as satisfying nonlinear order equations. The ordinary-order theorems reduce to exact subtree identities, not interval checks of purported zeros. The Arb 448-bit principal profiles separately certify nonzero higher residuals and their magnitude enclosures. All 1,205/all 7,813 ordinary order conditions follow from the short sufficient proofs. These are algebraic mathematical proofs backed by exact computational verification, not completed Lean formalizations.

## Empirical holdout and dependence

Only new formulas are tested on the five previously frozen independent ODE mechanisms of erk-accuracy-geometric-continuum-holdout: continuous nonnormal QR, affine-invariant SPD geodesic, LP central path, shallow-water and Vlasov–Poisson phase-space semidiscretization. There are six states × three steps per mechanism, reused reference endpoints, 360 new records and 4,680 isolated MPFR solves across intended and binary-significand 11/24/53-bit channels. No bad stages or unresolved predictions; maximum rigorous exact algebraic-tableau vs binary320 step discrepancy bound \(2.054\cdot10^{-97}\). A separate 18-record sensitivity study below reruns only one existing mechanism and a deliberately perturbed version of one formula. No new problem mechanism is counted.

The primary grouping gives six p10 outputs across five broad pedigrees: Stepanov, QD, Feagin, Hairer–Ono, Curtis. The p12 group gives three outputs across three author pedigrees. The relation between Hairer's and Feagin's symmetry constructions motivates the more conservative alternative combining Hairer–Ono and Feagin. This makes four p10 and two p12 pedigrees, and both analyses are recorded. Multiple methods within a family receive shared rather than independent weight.

As in the preceding comparison, for observed positive error ratios use their binary logarithms \(y\). For score-provided log ratios \(\widehat y\), the no-fit magnitude skill is \(1-\sum w(y-\widehat y)^2/\sum wy^2\), with baseline equal errors. The ranking fraction uses all non-tied valid observed pairs (predicted ties count one half). The experiment reports leave-model and leave-pedigree-out intervals and finite ratio coverage; it is not a fitted regression \(R^2\), PCA explanation of variance, or an inference that 1,260 rows are 1,260 independent formula families.

### Truncation

Author-pedigree grouping, p10 1,260 paired rows (14 formula pairs, 10 pedigree pairs), p12 270 rows (three formula pairs, three pedigree pairs):

| No-fit score | p10 skill | Rank | p12 skill | Rank |
|---|---:|---:|---:|---:|
| Conventional L1 | .51945 | .78444 | −.17245 | .51111 |
| Conventional L2 | .33015 | .69444 | −.48996 | .51111 |
| Conventional max | .02964 | .69444 | −.61203 | .51111 |
| Relative L1 | −.13902 | .70556 | .11862 | .71852 |
| Relative L2 | −.08389 | .66778 | −.05989 | .71852 |
| Relative max | −.02525 | .66889 | −.17876 | .71852 |
| Signed principal contraction | .94634 | .96167 | .75819 | .91111 |
| Signed two-grade contraction | .99995 | 1 | .99979 | 1 |

For p10, the magnitude comparison of the principal contraction has 96% weighted finite log-ratio coverage: Hairer10-nearby's exact grade-eleven chain residual vanishes, hence its principal error on the linearizable SPD problem is truly zero. The signed two-grade comparison has 100% coverage. On excluding entire mechanisms, the p10 conventional L1 rank ranges .7556–.8097; excluding whole pedigrees gives .6796–.8639. Merging the two symmetry lineages reduces conventional L1 p10 skill/rank to .32237/.71173, while at p12 it is −.28518/.34444. The two-grade prediction remains above .9998 skill and perfect ranking in both merged comparisons. These contractions depend on the actual ODE, state and step; they are not intrinsic scalar measures.

### Separate finite-precision channels

The exact leading nonzero binary-coefficient leakage grade and magnitude gives p10/p12 rank 0.8000/0.7407 and finite equal-grade magnitude skill 0.9914/0.5801; the signed three-grade leakage prediction is effectively exact here. This is a different quantity from ordinary exact-truncation residual. Actual arithmetic is considerably less predictable: small-step intrinsic signed-prefix energy shows p10 oracle-rounding skill 0.3855/rank 0.7644 and p12 skill -0.0623/rank 0.6370. Conditioning scores predict a specified direct-Butcher arithmetic convention, not an arbitrary algebraically equivalent implementation.

Median of the per-mechanism median matched ratios at q=53 (numerator first):

| Pair | Intended truncation | Coefficient storage | Arithmetic | Total increment |
|---|---:|---:|---:|---:|
| Ono10 / Hairer10-nearby | .378 | 1.001 | 1.051 | 1.103 |
| Ono10 / Stepanov10 | .321 | 1.996 | 1.240 | 1.441 |
| Curtis10 / Stepanov10 | .574 | 1.996 | .990 | 1.059 |
| Ono12 / Feagin12-nearby | 8.866 | 19.123 | 1.216 | 1.317 |
| Ono12 / QD12 | 3.628 | 2.771 | 1.325 | 1.428 |

The order-ten Ono reconstruction has substantially lower median truncation than Stepanov but larger actual binary53 total increment error. This is directly consistent with distinguishing exact discretization from floating-point behavior. No cost-per-RHS or adaptive accepted-step normalization is included.

## Why an arbitrarily small first nonzero coefficient can be misleading

The initial Hairer-family reconstruction chose the third free coefficient as a nearby rational, before enforcing its grade-eleven chain condition. Its ordinary order ten was already exact, and its first relative scalar chain residual at grade eleven was tiny but nonzero, approximately \(6.86\cdot10^{-20}\). The next chain residual at grade twelve was about \(-1598.49\). For the scalar test equation, the magnitudes of the two consecutive stability-function error terms are equal at

\[
 |z|=12\left|\frac{r_{11}}{r_{12}}\right|\approx5.15\cdot10^{-22},
 \qquad r_j=j!\,[z^j]R(z)-1 .
\]

Thus the near-zero first term does not govern the finite-step behavior at ordinary usable steps. The deliberately perturbed variant is compared on the SPD mechanism in near-chain-sensitivity.json, with a separately exact ordinary-order certificate. Its principal predicted error underestimates the actual error by up to \(2^{67.255}\), whereas the two-grade term recovers the correct scale. Enforcing the known grade-eleven chain condition exactly, by the affine equation described in CONSTRUCTION.md, gives a nearby exact formula with true scalar linear order eleven and avoids erroneously reporting an extremely tiny leading coefficient instead of its grade. The perturbed control is not counted as another family.

This is an exact mathematical reason for reporting grade and coefficient magnitude separately, and for using two-grade signed predictions when the leading contraction is canceled or tiny. No new universal accuracy scalar is proposed.
