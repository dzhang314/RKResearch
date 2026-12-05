# Domain-stratified independent holdout for RK accuracy measures

This is the first new application-domain holdout of the
[accuracy-factor study](../erk-accuracy-measures-first-comparison/FACTORS.md).
The objective is to validate robust low-dimensional directions and
then choose the smallest principled numerical scorecard, not to fit
the same original ODEs. This is exploratory empirical evidence,
not a claim of a representative probability distribution of real
engineering workloads.

## Methods and problems

39 exact rational explicit tableaux: 12 controls from the original
suite and 27 additional tableaux. The new families include
Bogacki-Shampine, Fehlberg, Cash-Karp and Dormand-Prince pairs (separate
outputs), SSPRK33/43, equal and unequal compositions of Heun and
classical RK4, and Euler extrapolation with ordinary and geometric
substep counts. Orders 2 through 8, up to 63 stages. All claimed
order conditions were checked over the rationals in methods.py.
These are distinct method families, not just retuned coefficients
in the earlier examples; some such as extrapolation are intentionally
cancellation-heavy controls. The sparsity structure is used in the
direct Butcher implementation without changing the order of nonzero
products. FSAL or other alternative implementations are not tested.

Twenty new ODE systems, grouped equally into ten application categories
in the primary analysis:

* Circuits/control: series RLC, closed-loop servo model, diode voltage.
* Thermal: three-room network, time-forced heat, radiative cooling.
* Mechanics: quadratic drag, elastic spring chain, vertical drag.
* Oscillations: radially damped nonlinear rotor.
* Chemical kinetics: reversible and bimolecular reactions.
* Population dynamics: two-population competition.
* Linear dynamics: nonnormal transport cascade, coupled modes.
* Semidiscrete PDEs: periodic heat and upwind transport (8 and 16 nodes),
  semidiscrete wave (16 states), three separate categories.

The linear examples use rational sparse matrices and independent
70-decimal-digit matrix exponentials for their true flow. Nonlinear
examples have analytic flows in systems.py. Validation compares
70 and 100 digit exponential entries (maximum discrepancy 4.98e-68),
differentiates the true flows numerically at the origin (maximum
residual 1.68e-41), and compares 192-bit to 256-bit same-tableau
trajectories for four representative methods over all twenty
problems (maximum normalized disagreement 3.72e-55).
These are convergence checks, not rigorous enclosure bounds.

Two dyadic starting states, two step sizes 1/16 and 1/32, time horizon
one, MPFR 24/53-bit solves versus 192-bit same-tableau and exact-flow
references. 6,240 rows, no failures. The exact local/global truncation
errors, same-tableau local/global arithmetic plus coefficient roundoff,
final total true-flow error, and separate coefficient-only and
arithmetic-only increment errors are all computed. The two starts
are not independent statistical draws; future experiments must
broaden timescales, initial states and application-specific scales.

## Factor analysis

Use the 35 tableaux of orders 2–5 (four p6–8 methods are measured but
there are too few at those orders for a within-order factor analysis).
On each system and condition, rank within each order, center and
standardize. As in the earlier analysis, average over meshes and
precisions per system, standardize each nonconstant system column,
and balance the five error mechanisms. Here additionally assign
equal total weight per application class within each error block.
Local and global truncation, arithmetic-only increment, coefficient
quantization, and whole-trajectory roundoff each have 20 systems.

| direction | explained rank variance | 95th percentile permutation null |
|---|---:|---:|
| 1 | .3995 | .1075 |
| 2 | .2968 | .0922 |
| 3 | .1028 | .0820 |
| 4 | .0390 | .0730 |

Top three explain 79.91%, compared with 70.97% in the first study.
The median top-three subspace cosines in 100 disjoint splits by
application **domain** are .995,.983,.941. The varimax-rotated
directions reproduce the same three error mechanisms.

| rotated direction correlation | arithmetic | truncation | coefficient quantization |
|---|---:|---:|---:|
| local truncation | .082 | .992 | .023 |
| global truncation | .101 | .992 | .005 |
| arithmetic increment | .945 | .000 | .274 |
| coefficient quantization | .354 | .001 | .931 |
| trajectory roundoff | .809 | .319 | .318 |
| principal error 1-norm | -.098 | .769 | .038 |
| principal error infinity-norm | -.107 | .860 | -.040 |
| max relative rooted-tree error residual | -.002 | .912 | .017 |
| output weight 1-norm | .802 | .201 | -.039 |
| absolute path sum | .692 | -.010 | .047 |
| max order-condition relative same-tableau sensitivity | .533 | .196 | -.050 |
| exact binary consistency RMS | .352 | -.108 | .683 |

The binary measure was calculated over exact periods for all 39
tableaux (maximum period upper bound 16,380). The sampled and exact
versions give the same within-order ranks in this sample.

**Independent-method sensitivity.** Excluding all 12 old controls,
23 new p2–5 tableaux remain for PCA. The leading three explain
81.86%; their domain-split median cosines are .996,.987,.947.
The aligned mechanisms are again distinct, but the third explained
variance (.0959) falls slightly below its 95th-percentile permutation
null (.1017), so evidence for three axes in this smaller method
sample is preliminary. In this subset the max relative tree residual
correlates .987 with the rotated truncation axis; weight 1-norm .659
with arithmetic; exact binary consistency .713 with quantization.
Varimax is descriptive and does not establish statistical independence.

## Per-class predictions

Domain-balanced median correlations of individual observed final
truncation errors within each order:

| order | tree 1 | tree 2 | tree infinity | relative infinity |
|---|---:|---:|---:|---:|
| 2 | .917 | .917 | .975 | .975 |
| 3 | .445 | .757 | .917 | .917 |
| 4 | .968 | .970 | .990 | .990 |
| 5 | .221 | .221 | .094 | .382 |

The high order-five family is a clear warning against prematurely
selecting the currently strongest overall scalar. The maximum
relative residual here is max over trees of order p+1 of
|t! b^T Phi_t(A)-1|, distinct from the principal coefficient
norm using 1/sigma(t). The two have different mathematical
interpretations and the new suite favors relative infinity.
Further validation should include nonlinear exact-flow systems
where diverse order-five trees are independently visible, and
longer, stiff or chaotic cases with convergence-checked reference.

Domain-balanced median within-order rank correlations with isolated
finite-precision arithmetic increment: output weight 1-norm .700,
absolute path sum .565, first path moment .535, max relative order
condition sensitivity .410. The simplest weight sum wins on
these small normalized steps; it is not a guarantee for other
Lipschitz regimes. Binary consistency RMS predicts coefficient-only
increment errors with balanced median .641, per-domain medians
.627–.660. Full per-domain results and new-only sensitivity are
in the transcripts.

This independent round confirms the main directions but not a
final scorecard. In particular, prior broad sample preferred
absolute path sum vs 1-norm in larger increment-error regimes.
Continue independently varying step sizes, time horizons,
stage counts, stiff and nonlinear systems, application-domain
weights, and quantization leakage at orders two and higher.

## Reproduce

The sibling first-comparison study supplies rational method/tree
utilities and exact coefficient rounding. Run in this directory:

    python methods.py
    python broad_study.py
    python quant.py
    python validate.py
    python analyze.py
    RK_NEW_ONLY=1 python analyze.py
    python aggregate.py

Dependencies: Python, numpy, scipy, mpmath, gmpy2, sympy. The
published aggregate gzip stores min/median/max across starts with
raw SHA-256; regenerate all individual data using the scripts.
