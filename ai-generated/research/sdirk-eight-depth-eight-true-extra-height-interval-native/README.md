# Exact allowable positions of the tenth row at true output-active depth eight

Let a lower triangular RK tableau over a characteristic-zero field have ordinary order at least eight, at most ten stages, and common nonzero diagonal `g`. Suppose there is no nine-edge dependency path ending at a stage with nonzero output weight. The [previous full eight-edge theorem](../sdirk-eight-depth-seven-closed-eight-original-edges-native/README.md) then makes the largest such length *exactly* eight. Write `N=A−gI`.

1. There are exactly ten physical rows, all ancestors of an individual nonzero weight. Choose one eight-edge walk. Its nine stages `p₀,…,p₈` are strictly increasing; each tap `A[pⱼ₊₁,pⱼ]` and the final `b[p₈]` are nonzero. Exactly one row `x` is off that chosen walk.
2. Let `a` be the longest number of edges arriving at `x` and `r` the longest number from `x` to a nonzero output. Both are actual path lengths. They satisfy `a,r ≥ 1` and `a+r ≤ 8`. On the chosen walk the corresponding pairs are exactly `(j,8−j)`. The extra row is on some full walk iff `a+r = 8`; it is not automatically on one.
3. In **every** admissible height cover (levels 0 through 8, strictly increasing over dependency edges), `pⱼ` has level `j`. The extra row can have level `m` **if and only if** `a ≤ m ≤ 8−r`. For every such `m`, the unique doubleton is `{x,pₘ}`; every other level has exactly one physical row. Rows at the doubleton need not have distinct abscissae. These are the actual possible covers of the *same* tableau, not a modification of its coefficients.

The graph part is general for width `H+2`. The ordinary longest-incoming cover forces the lower endpoint. The complement of the true longest-output height forces the upper endpoint, using the literal original weights, not normalized transpose weights. On the chosen walk both covers agree. To realize an intermediate level, keep these common walk levels and put `x` at the requested integer. An edge into `x` respects the lower cover, and an edge out respects the upper cover. Finally, in the RK application, two zero-level rows would have identical strict actions on every rooted row by induction, contrary to saturated full rank; two top-level rows would be distinct sinks, contrary to the previously verified uniqueness theorem. This gives the strictly interior endpoints. There is no order condition inferred solely from the graph controls.

Lean entry points: `DepthEight.physical_frame`, `DepthEight.Frame.interior_layout`, `DepthEight.Frame.all_rows_on_full_walk`; the stronger all-assignments equivalence is `FullSpine.Extra.exact_levels`. The source is module-style and checked on Lean 4.36.0; all twelve imported results report only standard axioms. Nothing here rules out an actual depth-eight or depth-nine tableau. The established real stage minimum is unchanged.

Replay from this directory:

```sh
python3 -Bu direct.py | cmp - direct-exact.txt
python3 -Bu replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -Bu replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > actual.txt
cmp actual.txt native-exact.txt
```

The independent graph replay enumerates all chronological graphs and compatible live output masks through five vertices, brute-forces all level functions, then checks literal spine realizations on ten rows with every extra position and incident-edge subset. It is not a replacement for the general native proof.
