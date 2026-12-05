# Empirical accuracy directions and a canonical quantization measure

This is an exploratory numerical study, not a proof that accuracy in
arbitrary applications has finite dimension. Use the independent system
families and method families in the continuing benchmark work to test
whether the factor structure generalizes.

## Block-balanced rank PCA

Use the 45 non-Euler methods. Within each order and experiment condition,
rank the median errors across methods (midranks for ties). Center and
scale within that order. Average the resulting vectors across step
sizes and precisions for each system/error mechanism, then normalize
each nonconstant column to unit variance. This avoids allowing absolute
error magnitudes, units, orders, or repeated meshes to dominate the PCA.
The five blocks are local truncation, global truncation, arithmetic-only
increment roundoff, coefficient quantization, and trajectory roundoff.
Local/global/trajectory use the nine exact-flow systems; increment and
quantization use 26. The primary analysis assigns equal total squared
column norm to each of the five blocks.

The explained rank-variance fractions of leading directions are
37.37%, 18.87%, 14.73%, 5.19%, 4.19%, 4.10%, ...
The first three sum to 70.97%. In 200 null replicates, independently
permute method labels within each order for each ODE system, preserving
the correlations of all error mechanisms measured on that same system.
The 95th percentile null fractions for the first four are 11.35%,
9.61%, 8.42%, and 7.46%, respectively. Thus three axes stand above this
specific permutation benchmark. This is exploratory parallel analysis,
not a population significance claim.

In 100 random disjoint splits by ODE system, the median cosines of
principal angles for the top-three method-score subspaces were
.990, .908, .781. The top-three subspace remained almost unchanged
under equal system weighting, equal problem-class weighting within
blocks, and equal error-mechanism weighting, with smallest cosines
.986, .983, .993 respectively relative to the primary subspace.
The top-three explained variance varied from .700 to .792 depending
on this weighting. Domain stratification here is coarse and not a
substitute for a broader independent test suite.

Orthogonal varimax rotation of correlations between the first three
method-score directions and each block mean yields the following
descriptive correlations (signs and ordering chosen for readability):

| error type | arithmetic | truncation | coefficient quantization |
|---|---:|---:|---:|
| local truncation | .058 | .969 | .094 |
| global truncation | .050 | .967 | .080 |
| arithmetic increment | .879 | .080 | .394 |
| coefficient quantization | .268 | .118 | .952 |
| trajectory roundoff | .914 | .041 | .111 |

Correlation of mathematical measures, ranked within order, with these
rotated directions:

| measure | arithmetic | truncation | quantization |
|---|---:|---:|---:|
| principal tree error 1-norm | -.130 | .688 | .000 |
| principal tree error infinity-norm | -.412 | .702 | -.088 |
| output weight 1-norm | .836 | .026 | -.002 |
| absolute path sum C(1) | .757 | .214 | -.043 |
| maximum order-condition Jacobian row norm | .698 | .217 | -.048 |
| exact long-run binary consistency RMS | .158 | .051 | .820 |

PCA finds orthogonal directions, not independent random variables. The
varimax interpretation is a descriptive rotation, not a new variance
decomposition or proof of statistical independence. Existing measures
explain arithmetic/truncation but conspicuously miss most of the
quantization direction. The output-weight 1-norm is indeed informative
in this view, despite the absolute path sum's stronger pooled
increment correlation in the previous analysis. Leave-one-method-out
rank regression using the five earlier candidate measures reveals
redundancy; adding all five to a single regression does not consistently
improve held-out prediction. Treat these as preliminary findings, not a
selection based on independent method families.

## Binary consistency defect

For a consistent tableau, let R_q be round-to-nearest binary floating
point with q significand bits, without exponent-range restrictions.
The consistency defect of the individually rounded output weights is

    d_q = 2^q (sum_i R_q(b_i) - 1).

A precision-specific quantity |d_q| is natural when the machine precision
is fixed. For rational b, define the precision-independent (but
binary-specific) quantity

    K_bin = sqrt(lim_{N -> infinity} (1/N) sum_{q=1}^N d_q^2).

The limit exists for every rational consistent b. For an arbitrary real
b one could use a limsup instead, but the statistical predictive
validity of that extension is not established by this study.

### Existence and exact computation

For any nonzero rational weight x, put e=floor(log2(abs(x))) and
write x/2^(e+1)=a/(2^j d), with d odd and the fraction reduced.
For sufficiently large q, rounding x to q significand bits is
equivalent to rounding 2^q x/2^(e+1) to the nearest integer, then
rescaling. Therefore

    2^q(R_q(x)-x) =
      2^(e+1) (nearest_integer(2^q x/2^(e+1))
                - 2^q x/2^(e+1)).

For q>=j the fractional part is determined by a*2^(q-j) mod d,
which is periodic with period dividing the multiplicative order of 2
modulo d. If d=1 the eventual rounding error is exactly zero. With
d odd there are no half-way ties in the eventual sequence. The sum of
the individual scaled errors is d_q because sum b_i=1. Hence d_q is
eventually periodic with period dividing the least common multiple of
the individual periods. Its limiting mean square is just the exact
finite average over one period and is rational; only the final square
root may be irrational. This is not the same as independently bounding
each coefficient perturbation by unit roundoff: actual rounding
directions of different weights may systematically cancel.

The leading coefficient quantization error of a step is
h*(sum_i R_q(b_i)-1)*f(y)+O(h^2) for fixed q and a smooth vector field.
In the small-step limit the consistency defect governs that source
of error before arithmetic is performed. At larger h, rounding
of A and higher-order conditions also matters. The definition does
not predict arithmetic roundoff, exact truncation error, or
representability in other bases.

### Numerical evaluation

An exploratory RMS over q=13,...,65 excluding q=24 and 53 had
correlation .739 with the rotated quantization direction and mean
leave-one-method-out R² .600 on the errors at the held-out precisions.
A simple nondyadic output-weight mass (sum of |b_i| for weights not
dyadic) gave .613 and .376. RMS of the maximum quantized order
residual, rather than just consistency, gave .255 and .116.

The exact finite-period algorithm evaluates all 46 rational tableaux,
including the longest period upper bound 17,602,200, with exact
integer accumulation. 230 checks at q=24,53,64,113,127 verified the
modular scaled defect against independently MPFR-rounded coefficients.
Using the exact long-run RMS improves the quantization correlation to
.820 and mean leave-one-method-out R² to .664. The latter is a
prediction of standardized within-order rank errors across systems,
not a physical relative-error magnitude or a guarantee on a new
method family.

## Reproduce

After generating the raw datasets as in README.md, run:

    python factors.py
    python factor-robustness.py
    python quant-proxies.py
    python quant-period.py
    python quant-validate.py
    python quant-evaluate.py
    python factor-plot.py

The numerical scripts require sympy in addition to the original
dependencies. The raw data are unchanged; do not duplicate them.
The plotting script uses the exact long-run RMS in its final panel.
