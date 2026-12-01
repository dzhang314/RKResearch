# The actual real ERK12 width-eighteen minimum complement

This is a scoped native residual chart and a separate structural cut,
not an end-to-end width-eighteen exclusion and not a new stage bound.
It uses the original strict tableau and ordinary HasOrder 12. Its
last-active index is not assumed to be the last physical index.

## New checked results

- `actual_minimum_masked_reverse_debit`: over a characteristic-zero
  field and with F6 rank 6, the rank of the original numerical grade-six
  annihilator projected to **any subset** of zero-weight coordinates is
  at most k5, the true raw quintic rank. Indeed the paid weighted F5
  has dimension 5-k5 and is in the kernel of that projection, inside
  the five-dimensional annihilator.
- `actual_minimum_masked_raw_six_budget` and
  `actual_minimum_original_zero_budgets`: if z is the original zero
  count and k6 the true raw sextic rank, z ≤ k5+k6+1. With literal
  physical origin removed, the count is ≤ k5+k6. No alignment,
  raw stability, or visibility is assumed.
- `actual_minimum_stable_raw_high_census`: stable raw kernel implies
  at most seven original zeros and at most six nonorigin zeros. If
  there are at least six total, then k5=k6=3, the effective
  head length is two, and its maximal invariant pure core is exactly
  the actual raw quintic. This does not establish the lower bound of
  six zeros for the as-yet-uncovered native cases.
- `actual_minimum_entirely_raw_quintic`: an entirely raw quintic
  forces both raw ranks 5 and 6 and an entirely raw sextic.
  `actual_width_eighteen_aligned_at_most_eleven_zeros` is an independent
  scalar bound for any aligned original last-active index, obtained by
  adjoining that living unit row to at least six living nonunit sites.
- `actual_real_minimum_width_eighteen_complement`: with the actual
  minimum pure ranks, the checked delayed growing visible exclusion
  leaves exactly four disjoint guard descriptions: nonaligned;
  aligned with the true last-active axis in E6; aligned delayed with
  stable true raw kernel; or aligned delayed with growing true raw
  rank and entirely raw F6. This is an exhaustive necessary
  disjunction, not an existence result for any branch.
- `actual_real_width_eighteen_remaining_branches_of_sharp` obtains
  the actual pure ranks (5,6) and the last-active complement from
  one explicit sharp-rank-7 exclusion. The independently
  published `actual_real_sharp_width_eighteen_false strict ho`
  has exactly that signature. This packet checks the parameterized
  dispatcher; it does not include a separate checked import join
  with that large independent sharp proof.

The mathematical real lower bound of nineteen is proved in the written
last-minimum completion. The native complements above still need
separate terminal-axis, nonalignment, stable-raw and entirely-raw
closures; written low-zero cases are not promoted to native facts.

## Rebuild

Module-first Lean, pinned Lean **4.36.0** and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No broad Lake build,
portable compiler reflection, or extra axioms. With the prerequisite
objects of the exact public sources on LEAN_PATH, run from this folder:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for module in ERK12WidthEighteenMinimumRawCoordinateBudget \
    ERK12WidthEighteenMinimumResidualRawStrata \
    ERK12WidthEighteenMinimumComplement; do
  timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$module.olean" "$module.lean" || exit $?
done
```

`SOURCE_ORDER.tsv` records direct public imports and emitted source
hashes; public endpoint baseline includes 54b9610a. In the worker's
restored setup, prepend the private merged Mathlib-only object root
before the project object roots. The original private single-thread
checks were 1.52, 1.89, and 1.89 seconds respectively. Every printed
axiom list is exactly `[propext, Classical.choice, Quot.sound]`.
