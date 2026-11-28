# The all-dirty ten-stage SDIRK8 case needs at least eight clocks

For a strict ten-stage SDIRK method of order at least eight over a
characteristic-zero field, suppose the literal quadratic stage
condition fails at all ten stages. Then the method has **at least
eight distinct abscissae**. This applies to signed coefficients,
without ordering the field.

1. The [all-dirty clock census](../sdirk-eight-all-dirty-clock-census/README.md)
   excludes six or fewer distinct clocks.
2. At exactly seven, the [seven-clock decomposition](../sdirk-eight-all-dirty-seven-clock/README.md)
   gives three doubled and four singleton labels, with the residual
   on singleton labels represented by a polynomial of degree at most two.
3. The [constant](../sdirk-eight-all-dirty-seven-constant/README.md)
   and [nonconstant affine](../sdirk-eight-all-dirty-seven-affine-final/README.md)
   cases are impossible.
4. In the genuine quadratic case the
   [endpoint ledger](../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/SYNTHESIS.md)
   forces the first and last labels to be singletons. The
   [both-singleton ledger](SYNTHESIS.md) excludes every actual prefix pair.

This is a clock-count lower bound inside the all-dirty equality case,
not an unrestricted stage-count improvement. Eight or more clocks
and the separate nine-clean-stage cases remain. The full argument
uses exact algebraic replays and supporting Lean scalar lemmas; it
is not one native Lean theorem.
