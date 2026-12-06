# Independent exact high-order RK tableaux and accuracy comparisons

## 1. Independent formula inventory

The earlier accuracy comparisons covered many independent ODE mechanisms but few high-order tableau pedigrees. This packet adds **20 exactly verified output tableaux from 12 broad author/construction pedigrees**, through order ten. Four embedded outputs are grouped with their parent construction. No new ODE census entries, fabricated variants, approximate decimal tableaux, or improved stage-count bounds are claimed.

| Output | Ordinary order | Active stages | Coefficients |
|---|---:|---:|---|
| Golden uniform | 6 | 8 | Rational |
| Huta first and second (two outputs) | 6 | 8 each | Rational |
| Lawson | 6 | 7 | sqrt(51) |
| Luther | 6 | 7 | sqrt(21) |
| Tanaka–Muramatsu–Yamashita embedded | 6 | 10 | Rational |
| Tanaka–Kasuga–Yamashita–Yazaki A | 6 | 8 | Rational |
| Tsitouras–Papakostas | 6 | 7 | Rational |
| Butcher | 7 | 9 | sqrt(21) |
| Tanaka–Muramatsu–Yamashita | 7 | 9 | Rational |
| Tsitouras–Papakostas embedded | 7 | 13 | Rational |
| Cooper–Verner | 8 | 11 | sqrt(21) |
| Curtis | 8 | 11 | sqrt(21) |
| Shanks | 8 | 12 | Rational |
| Sharp ninth-order pair, embedded | 8 | 16 | sqrt(6) |
| Tsitouras–Papakostas | 8 | 12 | Rational |
| Tsitouras ninth-order pair, embedded | 8 | 16 | sqrt(6) |
| Sharp | 9 | 15 | sqrt(6) |
| Tsitouras | 9 | 16 | sqrt(6) |
| Stepanov | 10 | 15 | Nested quadratic radicals |

Only trailing stages unused by the indicated output are removed. Historical attribution is distinct from exact verification of the mathematical coefficient transcription; see SOURCES.md for the primary references, exact-data sources, and inaccessible-primary-source caveats.

Two independent exact computations check every rooted-tree order condition and every residual at the next two grades. The first uses one integer denominator and explicit finite multiplication in a quadratic algebra. In Stepanov's exact coefficients the basis consists of the square-free monomials in \(x,y,z\), with \(x^2=3,\ y^2=7,\ z^2=147+42y\), and the positive roots. The exact decoding of the author's original file is included in tables.py. The second verifier independently enumerates tree shapes by adjoining one child to smaller trees, then converts the algebra to a primitive-element rational polynomial quotient (exact SymPy number-field conversion and FLINT arithmetic). It checks every residual by canonical tree shape. In particular, Stepanov's formula passes all 1205 conditions through order ten, and both implementations agree on all 1842 grade-eleven and 4766 grade-twelve residuals. Each formula also has an exact, certified nonzero next-grade residual in the intended real embedding. No new Lean formalization is claimed.

Write the factorial-relative and conventional residuals as

\[
 r_t\coloneqq t!\,\mathbf b^T\boldsymbol\Phi_t(A)-1,\qquad
 e_t\coloneqq\frac{r_t}{t!\sigma(t)}.
 \tag{1}
\]

The signed principal and next-grade profiles are archived. All tableau coefficients are correctly rounded to binary significand precisions \(q=11,24,53,113,320,384\). For irrational coefficients, the endpoints of an enclosing Arb interval must round to the same exact dyadic rational; precision is increased until this succeeds. Rational coefficients use exact-rational MPFR conversion, including exact binary ties. No printed finite decimal is assumed to be an exact algebraic value.

## 2. Frozen local comparison

We reuse the five independent exact-reference mechanisms of [the geometric and continuum holdout](../erk-accuracy-geometric-continuum-holdout): continuous QR on a nonnormal matrix, positive-definite affine-invariant geodesics, logarithmic central-path dynamics, smooth periodic shallow water, and a self-consistent Vlasov–Poisson semidiscretization. Six starting states and three dyadic steps per model are nested conditions, not independent model counts. The design and input hashes are in design.json. The preceding observations for ten order-six to order-eight published output formulas are re-used rather than solved again.

There are **1,800 new matched method/model/state/step observations and 23,400 MPFR step evaluations**, using the same direct Butcher arithmetic as the prior study. Every intended exact algebraic increment is also independently enclosed with 448-bit Arb. The largest certified absolute component discrepancy from its 320-bit MPFR computation is below \(5.04\cdot10^{-94}\). All truncation errors exceed the corresponding independently certified endpoint radius by more than 1000. No output record, numerical step or stage-validity check is missing, including the 11-bit runs.

Signed principal and two-grade coefficients are evaluated by formal RK steps in truncated Arb power series with exact algebraic coefficient enclosures, subtracting the exact rational Taylor series of the flow. This equals the signed B-series contraction; all coefficients through order \(p\) contain zero, and the coefficients at \(p+1,p+2\) give the signed error profiles. All compared nonzero coefficient norms are resolved by interval bounds; known exact zeros on the geodesic are retained. The earlier exact geodesic reduction to the scalar stability polynomial is independently checked with each new formula's own exact radical polynomial. The same formal expansion for the exactly rounded tableau through grade three gives the signed coefficient leakage. This evaluation method avoids enumerating the elementary differentials on the high-dimensional models. It requires problem-specific derivatives and is not a new intrinsic scalar.

Separate exact-arithmetic truncation, coefficient-only change, initial-data rounding, direct-Butcher arithmetic with either finite-precision RHS or once-rounded exact RHS, and total/stored-increment errors are recorded. Precision, states and step sizes are repeated conditions within a model.

## 3. No-fit results

For a same-order matched method pair, put \(z=\log_2(E_1/E_2)\) and use the analogous positive predicted score ratio \(v\). We report winner concordance and log-ratio skill

\[
       1-\frac{\sum w(z-v)^2}{\sum w z^2}.
       \tag{2}
\]

This is relative to the equal-error predictor and can be negative; it is not PCA explained variance. Each mechanism and each different broad pedigree-pair has equal weight, followed by equal constituent formula-pair weight and nested states/steps/formats. Undefined magnitude ratios are excluded with reported coverage, not replaced by an arbitrary logarithm floor. Primary panels contain all different-pedigree pairs with at least one new output. Separate new-versus-prior, new-only, prior-only, and full expanded panels are archived.

### Intended truncation

Each cell is skill (2) / winner concordance.

| Score | p6 | p7 | p8 | p9 (one pair) |
|---|---:|---:|---:|---:|
| Conventional L2 | .6548 / .7979 | .6132 / .8142 | .6422 / .8150 | -2.3448 / .4111 |
| Factorial-relative L2 | .7049 / .8385 | .6426 / .7772 | .8159 / .9046 | -2.1812 / .4111 |
| Factorial-relative maximum | .7544 / .8502 | .6404 / .8142 | .8354 / .8743 | -3.2860 / .4111 |
| Signed principal contraction | .99294 / .99575 | .78419 / .88827 | .99887 / .99185 | -.37252 / .74444 |
| Signed two-grade contraction | .999948 / .999249 | .999985 / 1 | .999943 / .999630 | .996142 / 1 |

The different-pedigree pair counts are 45, 9, 15 and 1 (respectively 66, 12, 25 and 1 distinct formula pairs). All intended cells are valid; the p6 principal ratio has 91.11% finite-positive coverage because the linearly superconvergent method's principal coefficient vanishes on the geodesic. All other displayed magnitude ratios have full coverage. Established zeros retain their natural winner ordering. No p10 ranking is claimed from a single exact new formula.

The relative maximum is a useful simple descriptor through order eight in this extension, but not universally preferable. For p7 its skill ranges from -.433 to .880 when omitting one entire pedigree. Both leave-model-out and leave-pedigree-out results are archived; the p9 leave-pedigree-out comparison is undefined.

Sharp and Tsitouras provide a useful order-nine contrast. Their conventional principal L2 norms are \(7.462\cdot10^{-7}\) and \(3.645\cdot10^{-7}\), respectively; the smaller norm does not reliably identify the more accurate method. All six tested unsigned norms rank only 37/90 cells correctly. The signed principal prediction gives 13/30, 24/30 and 30/30 winners as the step size decreases by factors 4 and 16; on the finest step its skill is .95270. Adding the next grade yields **90/90 correct winners**, .99614 overall magnitude skill and at least .98962 on every individual model block. This is a finite-step signed cancellation/visibility effect, not arithmetic roundoff. It supports keeping the next-grade signed profile as a contextual diagnostic, not assigning fitted weights to another intrinsic norm.

### Coefficient quantization and arithmetic

| Coefficient-only predictor | p6 | p7 | p8 | p9 |
|---|---:|---:|---:|---:|
| First leakage grade then magnitude: skill / rank | .8766 / .9571 | .8894 / .9951 | .9857 / .9393 | .8706 / .8815 |
| Signed leakage through grade 3 | >.9999 / .9999 | >.9999 / 1 | >.9999 / 1 | >.9999 / 1 |

Grade-then-magnitude skill conditions on same-grade positive ratios; rank also compares unequal grades. The signed contraction uses the actual rounded coefficients and is not just a first-order rounding estimate.

For arithmetic-only errors, first form RMS over the six nested states in the same model/step/format. The direct-Butcher small-step contextual energy uses signed output-prefix squared energy, power-of-two multiplication masks, squared weights for once-rounded RHS values, and the stage-add term weighted by the local Jacobian/state factor. It depends on the specified evaluation and noise model.

| Oracle-RHS arithmetic predictor: skill / rank | p6 | p7 | p8 | p9 |
|---|---:|---:|---:|---:|
| Static K0 | .8836 / .7046 | .8999 / .9210 | .9561 / .7911 | .9713 / 1 |
| Sum of absolute output weights | .9128 / .6346 | .9134 / .8963 | .9266 / .6807 | .9497 / 1 |
| Contextual energy | .9007 / .7238 | .9146 / .9506 | .9693 / .7963 | .9860 / 1 |

Full RHS arithmetic, stored-state errors, precision and omission-specific results are separately retained. Extreme coefficient cancellation in named methods can increase these aggregate scores without improving discrimination among ordinary well-conditioned formulas.

**Natural rather than contrived trade-off.** Tanaka–Muramatsu–Yamashita's nine-stage order-seven method has conventional principal L2 norm .003687 times Butcher's nine-stage order-seven method. Its median of the five model-median exact local-error ratios is .002301. Yet its largest absolute stage coefficient is 457.69 rather than 3.52; at binary53 coefficient-only leakage is about 3531 times larger, arithmetic-only error 1086 times larger, and total increment error 187 times larger. At binary24 the total error ratio is about 877. Both methods have identical ordinary order and stage counts. This independently illustrates why exact arithmetic accuracy and finite-precision behavior must remain separate.

## 4. Exact two-scale coefficient-rounding caveat

This is a compact addition to the existing [rational phase calibration](../erk-accuracy-rational-phase-rne-calibration), not a new default scalar.

For binary significand precision \(q\), put \(u=2^{-q}\) and assume unrestricted exponents and RNE. Let \(t=1/3\). Consider the five-stage tableau

\[
 \mathbf c\coloneqq(0,t,t,6,3/2)^T,\qquad
 \mathbf b\coloneqq(-8t,8t,t,-t,1)^T,
 \tag{3}
\]

with \(\mathbf c\) in the first column of \(A\) and all other columns zero. Then \(\mathbf b^T\mathbf1=1\), and

\[
 \mathbf b^T\mathbf c=1/2+(3t-1)^2 .
\]

Thus (3) has exact order two: \(A\mathbf c=0\) rules out order three. For \(q\ge2\), let \(\varepsilon=\operatorname{RN}_q(1/3)-1/3\). All the nondyadic coefficients round by the same substitution \(t+\varepsilon\), by signed dyadic scaling; 6, 3/2 and 1 are exact. The binary spacing at \(1/3\) is \(2^{-q-1}\), and the remainder after division by 3 gives \(|\varepsilon|=u/6\). Accordingly the coefficient-only changes in elementary weights are

\[
 \begin{aligned}
 \Delta_\bullet&=0,\\
 \Delta_{[\bullet]}&=9\varepsilon^2=u^2/4,\\
 \Delta_{[[\bullet]]}&=0,\\
 \Delta_{[\bullet]\# [\bullet]}&=-33\varepsilon+9\varepsilon^2+9\varepsilon^3.
 \end{aligned}
 \tag{4}
\]

The grade-two moment changes only at second power of unit roundoff, whereas the grade-three bush changes at first power. Thus the two local scales are \(h^2u^2\) and \(h^3u\). Their actual crossover depends on the elementary differentials and normalization. Neither the earliest affected grade nor a first derivative-based rounding score alone captures every case.

For any fixed rational tableau, eventual precision-periodicity of the normalized coefficient perturbations follows by taking a fixed binade and the residues modulo the odd denominator of each coefficient. Dyadic coefficients become exact. Over a common eventual period \(P\) in \(q\), each residue \(r\bmod P\) therefore has an exact representation \(\theta_q=\theta+uE_r\) with \(E_r\) rational. An elementary weight at tree grade \(j\) is homogeneous of degree \(j\) in \(\theta=(A,\mathbf b)\), so its coefficient-only change is exactly a rational polynomial \(\sum_{k=1}^j d_{t,r,k}u^k\). A nonzero polynomial has a first nonzero power \(k_{t,r}\) and eventually fixed sign. A finite precision can still be an isolated cancellation, and the joint period can be too large to enumerate.

At a fixed maximum tree grade, under the joint scaling \(h=u^\beta,\ \beta>0\), the dominant exponent in the maximum absolute weighted tree coefficient is

\[
             \min_{t:\Delta_t\not\equiv0}\left(\beta |t|+k_{t,r}\right).
             \tag{5}
\]

This lower envelope of affine functions yields a crossing at \(\beta=1\) for (4). It is a tree-coordinate calibration theorem, not a claim that actual ODE error vectors cannot cancel. Fixed precision with shrinking step prioritizes grade; high precision with fixed step prioritizes power of \(u\) in this finite weighted maximum.

The regression two-scale.py checks (4) exactly at every precision 2–128, using closed formulas and an independent direct rooted-tree calculation. It also surveys the 30 rational published output formulas in the combined inventory at every precision 4–113. None of the 3300 observed method/precision directions has a first affected grade with exponent above one or an isolated zero at the first polynomial grade; 3124 are beyond their eventual-period thresholds. This is **finite observed-phase evidence**, not an exhaustive common-period result. The analytic witness supplies the necessary caveat even though the simple descriptor works well empirically.

## 5. Reproduction and limits

Run reproduce.sh with Python, gmpy2, SymPy, python-flint and NumPy. Pass the prior geometric-continuum holdout directory if it is not the expected sibling. The exact mathematical coefficients, input hashes, signed profiles, independent verification, compact numerical observations and summaries are all retained. The optional source-transcription scripts accept locally obtained pinned sources; no network access or source software execution is needed for the main replay. No old method solves are repeated. No claims of universal ODE-population representativeness, global error ranking, new implicit methods or overall method optimality are made.
