# Precision-dependent stability geometry and a frozen-spectrum guard

**Result.** Independent conversion of the entries of a Butcher tableau can make its imaginary-axis reach (and left half-disk radius) exactly zero, even for classical RK4 and arbitrarily high precision. This is a near-origin sign effect, not necessarily a significant growth effect at the spectrum of a particular problem. A separate certified comparison of intended and stored stability polynomials at 85 archived frozen Jacobian centers detects both catastrophic finite-format failures in the endpoint archive, but also many negligible imaginary-axis crossings. It warrants a contextual check, not a new universal accuracy score or a binary accept/reject policy.

No ODE, reference solution or studied RK trajectory is reevaluated. The present analysis reuses the literal tableau, coefficient-conversion, model and endpoint archives; see the frozen [DESIGN.md](DESIGN.md). Rounding here refers to exact nearest-even conversion of the tableau to \(q\) significand bits with unbounded exponent range. The resulting mathematical RK polynomial is evaluated with exact/interval coefficient arithmetic. It is not a model of executing the RK formula at that precision.

## 1. Why a tiny order-condition residual can change a stability geometry measure discontinuously

For any real stability polynomial \(R(z)=1+a_1z+a_2z^2+\cdots\),
\[
|R(iy)|^2-1=(a_1^2-2a_2)y^2+O(y^4).
\]
For a real method of order at least two, \(a_1=1,a_2=1/2\) exactly. In the stored tableau write \(d_1=\widehat a_1-1\) and \(d_2=\widehat a_2-1/2\). Then the quadratic coefficient is
\[
2d_1+d_1^2-2d_2. \tag{1}
\]
These are two of the four actual conventional residuals used in the [three-grade coefficient-spectrum comparison](../erk-accuracy-three-grade-residual-validation). If (1) is strictly positive, the radius of the contiguous stable imaginary segment from the origin is zero. If it is strictly negative, that radius is positive. If it vanishes, the next even coefficient decides. Thus both signed residuals matter, even when extremely small. An unsigned first-order sensitivity bound cannot decide the sign.

In fact, whenever \(R'(0)>0\), positive imaginary-axis reach is equivalent to a positive left half-disk radius. Necessity is immediate. Conversely, \(\partial_x |R(x+iy)|^2\) is strictly positive throughout a sufficiently small neighborhood of \(0\), by continuity and its value \(2R'(0)>0\) at the origin. Stability of the imaginary-axis points in that neighborhood therefore implies stability at all points of a sufficiently small left half-disk. Every intended and stored tableau in this panel has positive \(R'(0)\).

### Exact example: same intended polynomial, different stored behavior

Classical RK4 and the \(3/8\) rule have the identical intended polynomial
\[
P_4(z)=1+z+\frac{z^2}{2}+\frac{z^3}{6}+\frac{z^4}{24}.
\]
Let \(u=2^{-q}\) and \(x=\operatorname{RN}_q(1/3)=1/3+(-1)^qu/6\), for any integer \(q\ge2\). The last equality follows from nearest rounding to the binade lattice with spacing \(2^{-q-1}\): \(2^{q+1}\) has remainder 1 modulo 3 for odd \(q\), and 2 for even \(q\).

Classical RK4 has exact dyadic stage coefficients. Its independently stored output weights are \((x/2,x,x,x/2)^{\mathsf T}\). With \(\kappa=3x\) and \(\alpha=\kappa-1=(-1)^qu/2\), the stored stability polynomial is \(1+\kappa(P_4(z)-1)\). Therefore
\[
|\widehat R(iy)|^2-1=
\kappa\alpha y^2-\frac{\kappa\alpha}{12}y^4
-\frac{\kappa^2}{72}y^6+\frac{\kappa^2}{576}y^8.
\tag{2}
\]
The intended imaginary-axis reach is \(2\sqrt2\). For **every even binary precision**, however large, the stored imaginary-axis reach and left half-disk radius are exactly zero. For odd precisions both are positive. This does not contradict uniform convergence of the polynomials on compact sets.

The effect produces a small unstable gap, not necessarily a large amplification. Along the even precision sequence, the first stable entry on the positive imaginary axis satisfies
\[
y_{\rm entry}\sim\sqrt6\,u^{1/4}.
\]
Indeed substitute \(y=u^{1/4}w\) in (2) and divide by \(\kappa u^{3/2}w^2\) away from zero; the expression extends to \(w=0\) and tends uniformly on bounded \(w\)-intervals to \(1/2-w^4/72\). This function is positive before \(\sqrt6\) and negative just after it. At 24 bits the exact isolated first stable entry is about 0.0382738611, despite a large stable interval beyond this gap.

In contrast, classical RK4's negative-real reach is **unchanged exactly** by this conversion. For real \(v\ge0\),
\[
24P_4(-v)=(v^2-2v)^2+8(v-3/2)^2+6\ge6.
\]
Since \(\kappa\le9/8\), the stored polynomial \(1+\kappa(P_4(-v)-1)\) is positive everywhere on that ray. Its modulus is at most one exactly when \(P_4(-v)\le1\). Thus the negative-real stable set is unchanged.

The \(3/8\) rule instead has exact dyadic weights; only \(1/3\) and \(-1/3\) in its stage matrix are affected. Its stored polynomial is
\[
1+z+\frac{z^2}{2}+\frac{1+x}{8}z^3+\frac{x}{8}z^4.
\]
Consequently
\[
|\widehat R(iy)|^2-1
=\frac{x^2-6x+1}{64}y^6+\frac{x^2}{64}y^8 .
\]
Its stored imaginary reach is \(\sqrt{6x-1-x^2}/x\), strictly positive at every such precision and tending to \(2\sqrt2\). The special preservation of the first and second consistency conditions is why it avoids the RK4 collapse. Both exact formulas and the archived coefficients are checked in verify_origin.py; the all-precision conclusions follow from the formulas, not just a finite precision test.

These observations argue for reporting the intended exact geometric stability measures as such, with a separate format-specific analysis when relevant. Neither conflating the measures nor ignoring the amplification margin is justified.

## 2. Exact stored-polynomial geometry on the existing method panel

Remove the exact alias He--Huang QD4 = classical RK4, leaving 51 distinct literal real explicit RK tableaux (orders 4--12). Reverify all 18,576 independently rounded coefficient slots at q11/24/53/113 against the exact rational or certified algebraic interval inputs. Also verify the 18 literal rational tableaux from the earlier high-order trajectory catalogue are identical. Obtain stability coefficients by successive exact interval products \(\mathbf b^{\mathsf T}\!A^{j-1}\mathbf1\); independently intersect the intended coefficient boxes with the archived exact scalar profile, and use the already established exact chain conditions through the certified linear order.

For the negative-real ray, isolate the positive roots of \(R(-v)^2-1\). For the imaginary ray substitute \(v=y^2\) and isolate the positive roots of
\[
\left(\sum_j(-1)^j a_{2j}v^j\right)^2
+v\left(\sum_j(-1)^j a_{2j+1}v^j\right)^2-1.
\tag{3}
\]
Both are exact rational polynomials for every stored tableau. Check the first nonzero coefficient at the origin. If it is negative, the first positive root of odd multiplicity is the stable interval's end; even multiplicities are not exits. If positive, contiguous reach is zero, and the first odd root, if any, is the first stable entry. All roots are isolated using FLINT/Arb with multiplicities and exact trace/disjointness checks. Square roots of the \(v\)-endpoints in (3) are outward enclosed. For 34 methods with exact rational intended scalar polynomials, the same calculation applies directly to the intended reaches; for the other 17, an exact rational interval check of the first nonzero near-origin coefficient suffices to decide initial imaginary-axis stability.

| Geometry classification | Exact intended | q11 | q24 | q53 | q113 |
|---|---:|---:|---:|---:|---:|
| Positive imaginary reach | 31 | 32 | 22 | 23 | 28 |
| Zero imaginary reach | 20 | 19 | 29 | 28 | 23 |
| Positive intended reach collapses | — | 16 | 18 | 13 | 12 |
| Zero intended reach becomes positive | — | 17 | 9 | 5 | 9 |
| Zero negative-real reach | 0 | 0 | 0 | 0 | 0 |

All classifications are resolved. For **50 of the 51** stored tableaux at each format, the sign is exactly the quadratic coefficient (1); the only exception is \(3/8\), whose first nonzero coefficient is at grade six. The same counts therefore hold for positivity of the left half-disk radius. The sign changes remain plentiful even at 113 bits.

The negative-real reach is much more robust in ordinary cases, but large coefficient cancellation can change it drastically at low precision. Among the 34 exactly compared intended scalar polynomials, the median relative negative-real reach change at q11 is \(2.78\cdot10^{-4}\). The outlier TanYam7 has intended reach 4.91253883185 and stored reach 0.34861116077 (only 7.10%); its embedded mate shrinks from 4.74477802723 to 0.46379045573. Such changes are not merely near-origin topology.

## 3. Certified scalar checks on existing frozen Jacobians

The separate contextual test uses the existing common 8H endpoint archive: five memory/electrodiffusion models and five high-dimensional computational models, their original step sizes \(H\) and \(H/2\), and q11/24/53. For the five memory models, use their 16 available certified-reference step-start centers for the fine grid, of which eight are the coarse-grid starts. The high-dimensional archive supplies only its original exact initial center; no later true-flow nodes are assumed. The 510 memory q113 cells are a separate extension. This is not a count of additional independent ODEs.

For each exact rational center and time, differentiate the existing polynomial monomial description symbolically in the state variables. Form its exact rational Jacobian matrix and characteristic polynomial. Check the degree, multiset of certified roots (with multiplicity), distinct root-isolation rectangles and exact trace. An eigenvalue with positive real part is a physical growing mode and is kept separate, not called a numerical instability. For the two nonzero roots with initially unclear real part, write the characteristic polynomial as \(E(\lambda^2)+\lambda O(\lambda^2)\); the corresponding negative real root of \(\gcd(E,O)\) certifies the pair is exactly imaginary. Exact zero eigenvalues give \(R(0)=1\).

There are 85 exact rational Jacobian centers and 984 eigenvalues, counted with multiplicity:
- 866 with negative real part;
- 83 exact zero;
- 2 nonzero purely imaginary;
- 33 with positive real part.

Every root role is resolved. Evaluate the intended and stored stability polynomials on \(h\lambda\) for nonpositive modes using directed Arb enclosures. A **format-induced loss** requires both a certified intended modulus \(\le1\) and a certified stored modulus \(>1\) at the same mode. Preexisting intended instability is separate. A stable cell here means only that *both* polynomials are stable on all its available nonpositive frozen modes. The finer mesh uses its own step-start center set. No result asserts stability on all points of a continuous reference tube, the actual rounded trajectory, the nonnormal Jacobian operator norm, or the full nonlinear RK derivative.

Across 25,020 method-format-center cells, there are 200,916 nonpositive mode occurrences and 9,900 physical positive occurrences excluded from the stability classification. There are 140 certified stored-only loss occurrences, 84 intended-unstable occurrences and 22 reverse (stored-stable/intended-unstable) occurrences. None of the possible-loss comparisons is unresolved.

| Format | Endpoint cells | All available nonpositive modes stable | Stored-only loss | Preexisting intended instability |
|---|---:|---:|---:|---:|
| q11 | 690 | 660 | 16 | 14 |
| q24 | 690 | 668 | 8 | 14 |
| q53 | 690 | 676 | 0 | 14 |
| q113 memory only | 510 | 510 | 0 | 0 |
| Total | 2580 | 2514 | 24 | 42 |

Every loss is already detected at the initial center. The memory path checks establish the additional sampled occurrences; they do not replace a path-stability theorem. The loss cells fall into three qualitatively different cases:

- **Generalized Langevin memory (GLE):** q11 TanYam7 and its embedded mate at the coarse step. Their intended modulus on the strongly dissipative mode is about 0.606605; the stored moduli are 2.84943 and 1.27521. This strengthens the earlier exact one-mode diagnostic by checking the complete frozen spectrum at all original starts. The observed total endpoint RMS errors are 4866.33 and 6.36361. Halving the step restores the frozen-mode stability classifications and reduces these errors to 0.0147344 and 0.00751236, respectively. Increasing to q24 at the original step restores the classification and reduces them to \(5.08\cdot10^{-6}\) and \(1.54\cdot10^{-6}\).
- **Positive-branch Bouc--Wen hysteresis:** q11 TanYam7 and embedded, both grids. A complex damped pair has intended moduli just below one and stored modulus above one, up to 1.02045. Both finer grid and increased precision need contextual checking; halving the step alone does not remove these four losses.
- **Forced thermoelastic model:** two purely imaginary modes at the exact initial state; 10 q11 and 8 q24 method/grid loss cells, carried by small modulus excesses. At q24 the largest stored modulus among these cells is only 1.00000001178, and the largest normalized endpoint total error is \(7.56\cdot10^{-8}\). These are mathematically genuine stability-region crossings but not catastrophic error cases.

The complete exact crossing enclosures are retained in the reproducible generated data, not just these decimals.

## 4. Actual endpoint errors and unchanged held-out scorecard

Use the previous matched endpoint error definitions, with separate truncation, coefficient, input and arithmetic channels. To describe severe failures here only, normalize the observed RMS total error by the exact initial-state RMS. A “gross” error is one exceeding that initial RMS, a deliberately disclosed descriptive threshold rather than a trained label.

All two gross errors in the 2,070-cell common-format archive are the GLE q11 losses above. Their normalized maximum is 18,454.88. None of the 2,004 stable cells or 42 preexisting cells has a gross error. The maximum normalized total among the stable cells is 0.05659. The 24 loss cells are only 2.84% of the hierarchically weighted common panel; only two are gross. In particular, treating each strict loss as a universal rejection would falsely conflate tiny boundary effects with practical failure.

We also repeat the established [joint total-error comparison](../erk-accuracy-cross-channel-cancellation) on the **same observations**, using the original held-domain/source plus constructor-family folds. The training sets and calibration are unchanged, including all original flagged cells when permitted by the original fold. Only the reporting subgroups are changed, so the guard is not fitted to observed errors.

| Pair subset | Same-order different-family pairs | Nominal RSS skill/rank | Held-domain calibrated skill/rank | Held-source calibrated skill/rank |
|---|---:|---:|---:|---:|
| All common cells | 7050 | .51195/.68668 | .70738/.69476 | .71100/.69675 |
| Both certified stable on available modes | 6745 | .49062/.68816 | .71567/.69487 | .72117/.69337 |
| A confirmed loss in either cell | 90 | .57979/.89646 | .63282/.90129 | .63243/.85193 |

Other subgroups, including intended-preexisting and neither confirmed nor possible loss, are available in the generated output; these are not necessarily disjoint pair groups. When both norm oracles and input conversion are known, observed-component RSS4 skill is .99599 on the whole fixed comparison; it is .99541 on the stable pair subset. Removing the instability crossings supplies only a small increment in calibrated intrinsic scorecard skill, and nominal skill does not improve. The earlier error prediction limitations therefore persist even without the flagged scalar modes.

The recommended use is a contextual stored-coefficient stability check, paying attention to the magnitude and horizon of amplification, not another intrinsic accuracy measure. Nonnormal/time-varying and nonlinear variational effects, input storage, truncation, and deterministic arithmetic need their already distinct analyses.

## 5. Reproduction

The script reads the prior source and data archives from repository siblings. It computes exact rational polynomials, certified root isolations, directed stability evaluations and the unchanged empirical comparisons; it does not generate a new ODE solution. The receipt pins every source/input and the deterministic raw data hash. Python 3.12.16, python-flint 0.9.0, gmpy2 2.3.2 and NumPy 2.3.5 were used. The independent exact-origin regression uses only rational arithmetic in Python and the existing stored-table archive.

    bash reproduce.sh

Fresh-process independent guard replay PASS: 2,825,270 raw bytes, SHA-256 8bf1237d6fb39e6cf99af1c730c4b130fd4d229b0b89e3aca8e5c45b604ae882. The normal replay need not retain the larger raw data. Optional --out writes the complete exact isolator endpoints, per-cell guard counts, crossing witnesses and comparison statistics; --verbose prints it. The reported floating descriptive values are not used to certify strict signs, roots or stability inequalities.
