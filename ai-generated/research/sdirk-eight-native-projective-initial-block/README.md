# Native common-root transport to the first homogeneous residue block

The [Lean module](../../lean/RKCert/ReviewedNative/ResidueLowestBlock.lean) starts from a *genuine* common root of actual multivariate polynomials. It proves the first homogeneous block at every normalized finite point must vanish after residue. This is a reusable native component of the source-level strict SDIRK8 lower bound, not a formalization of that entire result.

Let R be a commutative integral domain, k a commutative ring, ρ:R→k a ring hom, and let δ∈R be nonzero with ρ(δ)=0. For a polynomial P in finitely many variables, let d bound the total degree of **every original supported monomial from below**. For all x∈Rⁿ, P(δx)=0 implies that the sum of its degree-d monomials, after coefficient mapping, vanishes at ρ(x). The definition initialValue computes this genuine finite sum directly on P.support, not on the support after reduction. Degrees may drop at the residue. A domain is used only to cancel δᵈ before reduction.

The module has three public theorems:

- monomial_scale factors δ raised to the total exponent out of an actual finite monomial.
- initialValue_eq_zero proves the lowest-block result. The proof factors δᵈ out of the entire evaluation, **then** maps the resulting zero. Terms of higher original degree acquire a positive power of ρ(δ)=0. This handles δ with arbitrary positive valuation and does not assume a uniformizer.
- no_normalized_common_root turns an empty projective initial system into exclusion of an original common root of a polynomial family, when one normalized coordinate is 1. The target ring then needs to be nontrivial so that the residual direction is nonzero.

There is no RK, valuation-field, p-adic, number-field, finite-field, henselian or completeness premise. Concrete use still requires choosing the chart and its nonzero normalizing coordinate, proving integrality of all substituted coefficients, and supplying emptiness of the *actual* reduced projective system. To encode an exact finite jet one needs the supported coefficients up to the chosen degree and proof that all omitted terms have higher original degree; a list of modular samples is not a substitute.

Pinned native test: Lean 4.36.0 and the repository's Mathlib. The source uses only Mathlib.Algebra.MvPolynomial.Eval as a public import. PublicConsumer.lean imports the compiled file separately; all three declarations use only propext, Classical.choice and Quot.sound. Run with pinned package object directories on LEAN_PATH:

    python3 -B replay.py /absolute/bin/lean

The [dependency map](FORMALIZATION-PLAN.md) distinguishes what remains source mathematics from currently typed RK input. No ordinary stage limit or coefficient field is changed by this new generic module.
