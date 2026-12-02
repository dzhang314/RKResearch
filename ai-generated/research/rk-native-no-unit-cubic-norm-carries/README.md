# Exact Bézout certificate for the two deflated ERK12 norms

In any commutative ring of characteristic zero the two published deflated norm
polynomials have no common value of the argument at which both vanish.
The exact integer calculation does not assume that the argument is nonzero
or use approximate roots.

A fraction-free Euclidean algorithm produces integral cofactors of degree
65 with nonzero constant combination. Each cofactor is split into nine
blocks of at most eight coefficients. Add the two block products to the
current carry; the first eight coefficients vanish and the remaining tape
is the next carry. The initial carry is the negative of the nonzero
constant. The terminal carry is zero. Every transition is a separate
kernel check, and the terminal untrimmed calculation checks all 68 zero
coefficients before applying the lemma on trimming an all-zero tape.
Evaluating the transition identities at a common root then shows successively
that every carry evaluates to zero, contradicting characteristic zero.

Use the order in SOURCE_ORDER.tsv on Lean 4.36.0 and the pinned Mathlib
with the three upstream modules available. Each source and its separate,
fresh import went through the default serial check within 30 seconds.
Carry transitions 0 through 7 have no axioms, transition 8 has only
propext, and no_common_evaluation has only propext and Quot.sound. The
simp linter notes a redundant rewrite argument in the exit, with no
effect on the result. Receipt logs have trailing spaces removed; Lean
sources are byte-exact. WORKER_OLEANS.tsv records local checked object
digests, not additional required files.

The included generator takes the two public norm files directly. With
Python and SymPy available, it reproduces all twenty Lean files exactly.
For example, from the package directory run:

    python3 generate-no-unit-bezout-carries.py --check \
      --norm2 ../rk-native-no-unit-cubic-norm-2/RKNoUnitCubicNorm2.lean \
      --norm3 ../rk-native-no-unit-cubic-norm-3/RKNoUnitCubicNorm3.lean

This is an arithmetic endpoint only. It makes no independent claim about
the Runge–Kutta tableau that produced the two scalar constraints.
