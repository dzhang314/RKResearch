# Step-normalized two-grade RK error descriptors and modified-vector-field defects

## Objective and evidence

A principal error norm uses only order p+1 coefficients. Does the next grade give a small, more transferable intrinsic descriptor of accuracy? Can the coefficients at p+2 be separated into information genuinely new at that grade and transport of the leading defect?

This study uses the same 26 exact order-five through order-eight explicit RK formulae and 45 independent cached workloads as the preceding signed-profile transfer study. All comparisons reuse the existing two step lengths H and H/2, at one common initial state per workload. No numerical RK step, trajectory, reference-flow integration or application-census increment was added. The only newly computed field data are the missing grade-ten elementary differentials on the 57 previously existing source states (45 have actual higher-order errors; 12 were the earlier principal-only tranche). There are 719 rooted trees at grade ten. The sum of all exact Taylor/tree coefficients agrees with independently computed tenth Taylor coefficients to maximum norm-scaled discrepancy 2.395e-13. The 12 principal-only cases are not used in the actual-error comparisons.

Comparisons remain within one classical order. Literature and extrapolation controls are reported separately. Each independent construction family gets equal weight; a pair of tested method families is excluded completely before any learned signed basis is computed. For a fixed stage-budget heldout panel, its entire stage budget is also excluded from the training basis. Source, domain, subtype and formulation are balanced hierarchically, not by counting individual method/mesh/state repetitions as independent experiments.

## 1. Two consecutive grades

Put n=p+1. For each rooted tree t of grade k define the signed relative and conventional residuals

\[
 r_t\coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1,
 \qquad e_t\coloneqq\frac{r_t}{t!\,\sigma(t)} .
 \tag{1}
\]

Let \(\mathbf r_k\) and \(\mathbf e_k\) be their grade-k vectors. For the conventional coefficients write \(L_k\) for the matrix of elementary differential columns, evaluated in a specified ODE at a specified point. (For relative coefficients use the columns divided by \(t!\sigma(t)\).) The normalized two-grade local error vector is

\[
 \frac{\Psi_h(y)-\varphi_h(y)}{h^n}
   = L_n\mathbf e_n+hL_{n+1}\mathbf e_{n+1}+O(h^2).
 \tag{2}
\]

For a nonautonomous equation the independent time is first augmented as a state coordinate; the residual time component vanishes at both of the grades concerned. The measured norm is the RMS over the original state coordinates.

An intrinsic two-grade vector of norms, say

\[
(D_0,D_1)\coloneqq
(\|\mathbf e_n\|_2,\|\mathbf e_{n+1}\|_2),
\tag{3}
\]

requires no choice of step. The relative version uses \(\mathbf r_k\). A pair of tableaux can be compared by simultaneous dominance of both norms; no exchange rate between the grades need be selected. This is a partial ordering, not a universal prediction of actual error.

To combine the grades at a specified dimensionless step scale, take

\[
 \theta\coloneqq h\frac{\|L_{n+1}\|_F}{\|L_n\|_F}.
 \tag{4}
\]

Under a uniform state transformation \(\tilde y=a y\) and time transformation \(\tilde t=b t\), the grade-k elementary differential columns scale by \(a/b^k\) and \(\tilde h=bh\). Thus \(\theta\) is unchanged. A positive-weight quadrature score is

\[
 \frac{\|L_n\|_F}{\sqrt d}\sqrt{D_0^2+\theta^2D_1^2} .
 \tag{5}
\]

Here d is the state dimension. The corresponding triangle score replaces the square root by \(D_0+\theta D_1\); by Cauchy–Schwarz it bounds the norm of the **truncated** expression (2), not its unknown higher-grade remainder. We also compare a unit-reference aggregation of the intrinsic norms, without reference to a problem. The unit-reference aggregate is a comparator, not a canonical physically normalized step. Equation (5) supplies a dimensionless contextual weighting and avoids fitting error outcomes, but requires field information. It is not a new purely tableau-only scalar; moreover nonuniform state-coordinate transformations can change the Frobenius norms.

### Exact rank of the grade-extended descriptor

| Classical order | Principal trees | Next-grade trees | Method count | Principal signed rank | Two-grade signed rank | Principal / two-grade centered ranks |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 20 | 48 | 12 | 10 | 12 | 10 / 11 |
| 6 | 48 | 115 | 6 | 6 | 6 | 5 / 5 |
| 7 | 115 | 286 | 4 | 4 | 4 | 3 / 3 |
| 8 | 286 | 719 | 4 | 4 | 4 | 3 / 3 |

All ranks are certified by rational elimination. On the current p=5 panel the next grade contributes two genuinely new signed directions. At higher orders, the existing small inventories already have full available rank. Centered rank limits must not be mistaken for universal dimension claims.

## 2. Separate the independent next modified-field defect

There is a mathematically natural cross-grade coordinate change. Write the two error vectors as functions of state, \(\mathbf d(y)\) and \(\mathbf q(y)\), so that

\[
\Psi_h(y)=\varphi_h^f(y)+h^{p+1}\mathbf d(y)+h^{p+2}\mathbf q(y)+O(h^{p+3}).
\]

The formal modified vector field through this order is

\[
 f_h\coloneqq f+h^p\mathbf d+h^{p+1}\mathbf m,
 \qquad
 \mathbf m\coloneqq\mathbf q-\tfrac12(Df\,\mathbf d+D\mathbf d\,f).
 \tag{6}
\]

To see this, substitute \(f_h\) into the first two terms of its flow expansion. The first term adds \(h^{p+1}\mathbf d+h^{p+2}\mathbf m\); the second adds \(h^{p+2}(Df\,\mathbf d+D\mathbf d\,f)/2\). Every perturbation in the higher flow terms has grade at least p+3. This is a formal local coefficient argument, not an assertion that the infinite modified equation converges.

There is a fixed linear map on rooted trees implementing this subtraction. The extension [t] represents \(Df\,F_t\). Differentiating the elementary differential \(F_t\) in the direction f adds one leaf at each vertex of t, with multiplicity when different vertices produce the same rooted shape. Let H be the grade-n to grade-(n+1) matrix whose column for t is half the formal sum of its extension and these leaf grafts. Then

\[
 \mathbf m_{n+1}\coloneqq\mathbf e_{n+1}-H\mathbf e_n.
 \tag{7}
\]

No new fitting coefficient or metric is involved. In particular the leading defect and its independent next correction represent the same information as the original two signed grades, through an invertible block shear. The relative-coordinate map is \(D_{n+1}HD_n^{-1}\), where \(D_k\) is the diagonal matrix of \(t!\sigma(t)\) at grade k. The linear chain column of H maps to the next chain with coefficient one. Thus its corrected scalar coefficient is exactly the next Taylor defect minus the preceding defect, agreeing with the corresponding coefficients of \(\log R(z)-z\).

All columns, including 286 order-nine trees, are constructed with exact integer graft multiplicities. The sparse maps have 114, 309, 841 and 2,318 nonzero entries for p=5,6,7,8. A separate exact scalar-arity monomial differentiation count checks every column. The corrected coefficients are formed in rational arithmetic and the joint ranks are unchanged. For every tested field and mesh we also replay the same physical signed vector in the two coordinate systems:

\[
 (L_n+hL_{n+1}H)\mathbf e_n+hL_{n+1}\mathbf m_{n+1}.
 \tag{8}
\]

The computed magnitudes agree with the original two-grade contraction. Consequently this is a comparison of **coordinate systems**, not two different algorithms or truncated B-series.

The median conventional norm of \(\mathbf m_{n+1}\), divided by the norm of the original next defect, is .837, .742, .728 and .731 respectively by order. The subtraction can increase individual magnitudes (one p=6 method has ratio 1.784). A smaller correction is not itself evidence of better predictions or lower exact descriptor rank.

## 3. Held-out actual magnitudes

The fine-step error statistic is the no-fit pair-log score used in the preceding transfer study: one minus weighted squared log-ratio prediction error divided by weighted squared actual log-ratios. The baseline predicts equality of every pair. This is not PCA explained variance. Zero predicted magnitudes never receive arbitrary log floors; all coverage is recorded. Every two-grade signed prediction shown in the main table has full positive-score coverage.

| Scalar score, all methods | p=5 | p=6 | p=7 | p=8 |
|---|---:|---:|---:|---:|
| Relative principal ℓ₂ | .7891 | .4389 | .4725 | .0408 |
| Conventional principal ℓ₂ | .7386 | .3049 | .2646 | −.6075 |
| Relative raw unit-two-grade | .5783 | .3237 | .3227 | −.3680 |
| Relative modified unit-two-grade | .6639 | .4514 | .4659 | −.0119 |
| Relative raw contextual two-grade ℓ₂ | .7831 | .4401 | .4847 | .0389 |
| Relative modified contextual two-grade ℓ₂ | .7798 | .4356 | .4697 | .0357 |
| Conventional raw contextual two-grade ℓ₂ | .7300 | .3040 | .2619 | −.6015 |
| Conventional modified contextual two-grade ℓ₂ | .7252 | .3022 | .2586 | −.6049 |

The modified unit aggregate consistently improves the corresponding relative raw aggregate, but it seldom outperforms the plain principal norm. In particular the physically weighted grade ratio does not produce a robust advantage. At H/2, the median relative-coordinate grade scale \(\theta\) is about .012 in every order; the conventional-coordinate median is about .047–.063. Thus the grade-aware result is often close to the principal scalar for this actual mesh. Cases with larger grade scales are included; there are no zero map norms here.

The parameter-free **relative grade-norm dominance** rule gives fine-step pair concordance .917, .793, .751 and .609 on coverage .889, .936, 1.000 and .722. Subtracting the canonical transport changes those to .916, .793, .751 and .631 on .938, .936, 1.000 and 1.000 coverage. These are descriptive results; wider coverage is not necessarily stronger discrimination.

Problem-specific signed contractions, which use the actual derivative maps, are much more informative:

| Problem-specific score | p=5 | p=6 | p=7 | p=8 |
|---|---:|---:|---:|---:|
| Principal magnitude | .9782 | .9328 | .9597 | .8699 |
| Transported leading modified-field magnitude | .9786 | .9389 | .9657 | .8560 |
| Raw individual grade magnitudes in ℓ₂ | .9836 | .9734 | .9430 | .9751 |
| Modified individual grade magnitudes in ℓ₂ | .9838 | .9746 | .9475 | .9657 |
| Correct signed two-grade contraction | .9926 | .9911 | .9633 | .9325 |

The individual-grade magnitudes ignore coherent cancellation even though they use the field. Their apparent advantage for some finite meshes cannot be promoted to an asymptotic error identity.

## 4. Transferable dimensions: whole-family holdout

Train signed PCA bases only on other methods of the same order, balancing construction families and normalizing each training descriptor to unit length. For every tested pair, **neither construction family is present in its learned basis**, including for the fixed-budget controls. The heldout method's own signed coefficient vectors are projected into that basis and contracted against derivatives in an independent application. This requires known test coefficients and field geometry; it does not forecast a method's coefficients without seeing them.

Three comparisons are useful: a fixed unit-reference joint basis; a joint basis with grade scaling \((\|L_n\|_F,h\|L_{n+1}\|_F)\) for that specified field; separate grade bases with equal dimension allocation. For the modified coordinates the first map is (8)'s transported map. These constructions use no heldout error outcomes. *Contextual* bases do depend on the given field and step; only the unit-reference and separate bases are fixed method-side subspaces.

Using the first three available directions:

| Relative coordinate reconstruction | p=5 | p=6 | p=7 | p=8 |
|---|---:|---:|---:|---:|
| Principal-only (previous grade) | .8264 | .6459 | .5419 | −.3163 |
| Raw joint, fixed unit reference | .5615 | .5911 | .5619 | −.2835 |
| Modified joint, fixed unit reference | .5403 | .7161 | .2601 | −1.3103 |
| Raw joint, contextual grade scale | .7893 | .5923 | .5873 | −.1072 |
| Modified joint, contextual grade scale | .7986 | .5890 | .5395 | −.2050 |

Entries are actual fine-step log-ratio skills. At order seven/eight only two training families remain when holding both compared families out, so these entries saturate at **two** directions. Full available ranks, separate grade bases, measured retained profile skill, and same-stage/published subsets are recorded. With two literature methods at those orders the literature-only heldout basis is undefined; no synthetic controls are silently substituted into that panel.

For context, in-panel relative joint signed shape energy of the first three components is .819, .947, .969, .975. At the fine mesh, actual contextual-profile reconstruction using the family-heldout raw relative top-three basis retains weighted coordinate skill .896, .771, .595, .523; modified counterparts .896, .772, .585, .520. These profile-space numbers use their own chosen coordinate metrics, not physical prediction skill. A unit-reference projection can have negative contextual reconstruction skill because it is not orthogonal in the physically weighted grading metric. The high in-panel energy is not evidence of broad transferable dimensions.

## 5. Step response gives a stronger diagnostic than pair ranking

For each method and workload define the step-normalized magnitude \(E(h)/h^n\), and compare H with H/2. The individual response is the log-ratio of those normalized magnitudes; the pair response is the difference of those log-ratios between compared methods. The baseline of zero predicts no change in the normalized errors. Both responses expose behavior that a step-independent norm cannot describe.

| Weighted actual method/workload observations | p=5 | p=6 | p=7 | p=8 |
|---|---:|---:|---:|---:|
| Normalized error decreases with larger h | 61.56% | 60.54% | 75.29% | 73.21% |
| Decrease around 1% or larger | 51.47% | 47.19% | 60.43% | 55.42% |

These are proportions in the balanced panel, not population frequencies. For fixed field maps, every positive monotone combination of the two unsigned grade magnitudes is nondecreasing as h increases. It cannot predict the substantial number of observed negative responses. The modified transport map does depend on h and therefore can generate a decreasing contextual magnitude, but this alone does not guarantee accurate slope predictions.

Two-grade exact signed contraction gives pair-response log-ratio skills .0904, .3210, −1.3098 and −1.6473. It predicts the **direction** of the response much better: .9642, .9842, .9586 and .9648 sign concordance. The baseline RMS of those actual pair responses is .333, .359, .154 and .346 respectively. Small changes, especially after subtracting two nearby method errors, are more demanding than accurate same-step ordering.

Testing additional signed grades with the *already existing* maps explains much of the discrepancy:

| Pair response skill | p5 all | p6 published | p6 fixed-R pair |
|---|---:|---:|---:|
| Principal only | 0 | 0 | 0 |
| Through p+2 | .0904 | .7339 | .7990 |
| Through grade 9 | .8685 | .9834 | .9970 |
| Through grade 10 | .9934 | .9942 | .9998 |

The extrapolation controls make all-p6 response substantially harder (through grade ten .1194). At p7 the grade-ten truncation is still inadequate for some finite meshes, and at p8 no grade above ten was computed. A truncated signed expansion need not approximate the finite-step response in every regime. Its coefficients remain mathematically exact. This is not a reason to omit cross-grade signs; it is a reason to control asymptotic scale and higher-grade tails.

## 6. Fixed scalar-stability controls

The literature pair DP65/Verner65, both eight-stage order-six with identical stability polynomial, provides a particularly informative comparison. The previous grade-seven principal predictor had fine-step log-ratio skill −.7475. The grade-eight signed correction raises this to .9863; normalized between-step response skill is .7990. The transported leading modified-field term alone raises fine skill to .4782, and the unsigned modified-grade magnitudes yield .6506. The exact signed total is unchanged by the shear and matches .9863. Intrinsic modified unit and contextual norms remain near zero or negative in this difficult pair. Through grade ten the fixed-pair fine magnitude and step response reach .999999864 and .999765010 respectively.

A second control uses the eight existing ERK5(6) tableaux within each fixed-stability-polynomial synthetic block, at the nineteen independently sourced gap IVPs already run before this project. The exact grade-six descriptor rank is three; including grade seven increases it to **six**, with centered rank 2 to 5. Neither an affine two-dimensional support nor a simple linear fit to the principal residuals describes the full two-grade family. The invertible modified shear preserves these ranks.

| Fine-step no-fit score | α=1/720 | α=1/1000 |
|---|---:|---:|
| Relative principal ℓ₂ | .6868 | .2253 |
| Relative raw unit two-grade | .7101 | .2321 |
| Relative modified unit two-grade | .7173 | .2771 |
| Relative raw contextual | .6878 | .2262 |
| Relative modified contextual | .6875 | .2273 |
| Full signed two-grade | .999715 | .999982 |
| Signed normalized pair-step response | .96434 | .95085 |

These are parameter variants of **one** construction family, not additional independent method-family samples. No whole-family extrapolation claim is made for those controls.

## Conclusion

The modified-field defect is a mathematically meaningful, parameter-free cross-grade separation. It removes the known derivative transport of the leading error, agrees exactly with the scalar log-stability expansion, and often shrinks the next residual norm. But it does not generally reduce exact descriptor dimension or yield consistently better heldout scalar score skill. No new default one-number two-grade norm is justified by these experiments.

The grade-wise signed vectors remain the most informative intrinsic descriptors. Retaining the independent modified next defect is useful when studying structural formulas or modified equations; a chosen scalar norm of it is only a summary. Normalized finite-step response clearly requires signs and sometimes higher-grade information. The intrinsic principal magnitude, the separate next defect, and contextual prediction should not be conflated.

## Replay

Use the previous signed-profile transfer packet via `RK_PREV_TRANSFER` (defaults to the local preceding lane). That packet supplies the exact source-coded derivative maps for grades six through nine, all cached fine/coarse actual errors, method-family metadata, and the transitive inputs to its scripts. The existing benchmark and gap matched-polynomial cache remain separate inputs. See their source receipts.

With NumPy, gmpy2/MPFR and the previous modules' dependencies:

```sh
# Optional grade-ten elementary differential regeneration only:
OPENBLAS_NUM_THREADS=1 python grade10.py --workers 3

OPENBLAS_NUM_THREADS=1 python study.py
OPENBLAS_NUM_THREADS=1 python modified.py
OPENBLAS_NUM_THREADS=1 python tail_check.py
OPENBLAS_NUM_THREADS=1 python synthetic.py
```

The outputs contain exact rank and transport checks, all group/family-heldout retained-dimension ranges, source and domain sensitivities, norm dominance, coverage, same-step and slope skill, and the synthetic fixed-polynomial controls. The compressed grade-ten data are derivative maps, not copied numerical trajectory caches. No new stage-count claims or Lean theorems are made.
