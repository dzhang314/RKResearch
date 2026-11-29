# One or two repeated scored slots cannot complete the double-low ERK10 splice

**Scoped exclusion.** Keep the [double-low seven-row prefix and common size-six source](../erk10-double-low-singletons/README.md), with `h w(w−1)(w−2)≠0`, the origin, two released low scored rows, and six additional strict high scored rows. Every scored row is point-exact through size five, and every size-six scored defect is `H_i ε_t` for that same common source. All scored clocks are off the endpoint `1`; unlike in the singleton packet, some may repeat. Suppose a true actual `ℓ₁` output `β` pays every rooted profile through size nine. Then the following are impossible over a characteristic-zero field:

- Exactly one repeated scored clock (one pair, all other scored clocks simple).
- Exactly two repeated scored slots, whether a triple or two pairs. The actual nonzero reverse seed may be supported on one or both pair clocks.

Three or more repeated scored slots, an old scored endpoint, and different low defect sources are not excluded. This is about a construction strategy for a 13-row shifted precursor, not an unrestricted 14/10 stage lower bound.

## Physical support and paid removal

The four rough directions in the singleton proof are still genuine pure differences on precisely physical rows `2,3,4,6`: their cutoff follows from the common source and their exact literal minor from the two low releases, not from scored-clock distinctness. They span those four coordinate directions at rooted size six. This continues to hold in every literal prefix containing the low head. If a row is paid through size at least seven, it and its genuine one-step shifted tap thus vanish on the four rough rows. Every row used here is supported on the remaining scored physical rows. No assumptions about signs, cancellations, or nonzero individual weights are made.

Let `p` be a row exact for `ℓ₁` through rooted size `r`, and let `σ=2pA−pY`. The actual one-clock identity says `σ` annihilates every rooted column through size `r−1`, so in particular its grouped clock masses are zero whenever there are at most `r−1` distinct scored labels. This is just the Vandermonde test on scalar monomials `0,…,r−2`. Strictness gives `σ_i=−p_i(1−c_i)≠0` at the last nonzero physical index `i` of `p`; such an index exists because `ℓ₁(1)=1/2`, and all scored clocks are off the endpoint. Neither `p` nor `σ` has support after that index.

When `σ` lies on one physical clock cohort, `σY^j=(1−c_i)^j σ`. Thus the row

```
p' = p − (p_i/σ_i) σ
```

is zero at the actual last active index and still exact through size `r−1`. Moreover, each actual scalar reflected output `pY^j/(j+1)!` keeps its true exact reads of any size at most `r−1`, because its change is again a scalar multiple of the real null row. These are literal physical row updates and truncations: the strict earlier tableau and its rooted data stay unchanged. This works for a triple even when no two individual stage columns are equal. It never inverts a grouped mass, and it never presupposes any pooled coefficient nonzero.

## One duplicate: two simultaneous reads on the actual 12-row prefix

There are eight distinct scored values, so the original seed at `r=9` is a single real contrast on the one physical duplicate pair. Its last nonzero coordinate is at the later repeated occurrence: the nonzero contrast has both pair coordinates, so the earlier occurrence cannot be the last output. Remove that latest read by the rule above; call the resulting row `p`. Its `ℓ₁` read and its pointwise `q=pY/2` read for `ℓ₂` both pay all profiles through size eight. For the latter, the original actual identity follows by attaching a reflected clock, which costs one grade to `β` at size nine. These facts hold also if the pooled pair mass vanishes prior to any later inference.

The retained scored clocks are distinct. If at most seven of them can be used by chronological support, the new seed `2pA−pY`, null through size seven, would be zero by the seven scalar moments, contradicting its nonzero terminal coordinate. Consequently the removed physical row was 13, the retained prefix is the full first 12 with eight distinct scored clocks, and its last physical weight is live. This uses only earned support, not the assumption that a pair sum is nonzero.

On that literal prefix take `v₀` to be the monic product of `(X-c)` for the five first scored clocks, evaluated on the scored rows and zero on the rough rows. It is a genuine size-six member by the four supported rough directions and the degree-five clock columns. Its suffix consists of the last three physical rows. Let their distinct reflected clocks be `y₀,y₁,y₂` and put `v_{j+1}=(Y−y_j)v_j`. The nonzero new seed, supported on eight distinct scored clocks and null through size seven, is their barycentric row. It annihilates the actual `A v₀` on its last two possible coordinates, so `A v₀=α₀ v₁`; `A v₁=α₁ v₂` by literal chronology, and `A v₂=0`. All `v_j` are true rooted columns through size `6+j`. The terminal pair is actual, with `g₂=p v₂≠0` and `y₂≠0`.

Set `g_j=p v_j`. The exact next shifted scalar reads at `j=0,1` give `qv_j=α_j g_{j+1}`; `qv₂=y₂g₂/2` since `q=pY/2` and `v₂` has just the terminal support. At `v₁`, the paid `qY` word gives `2y₁α₁+y₂=3α₁y₂`, so `α₁≠0`. At `v₀`, the paid `q A Y` word gives `2y₀α₀+y₂=4α₀y₂` after canceling the live `α₁g₂`. This second word costs exactly two, so is paid at rooted size eight. From the same two words for `p` one has

```
y₁g₁+g₂=2α₁g₂,
y₀α₀g₁+α₁g₂=3α₀α₁g₂.
```

The four identities force `y₀=y₁` without dividing by either clock. Indeed multiply the second `p` equation by `y₁`, use the first, and cancel `g₂` to obtain `y₀α₀(2α₁−1)+y₁α₁(1−3α₀)=0`. Twice this equation and the two shifted equations give `y₂(α₁−α₀−α₀α₁)=0`. Eliminate that factor from `α₁` times the first shifted equation minus `α₀` times the second shifted equation, using the ordering by `y₀` then `y₁`. The result is `2α₀α₁(y₀−y₁)=0`. Both advances are live from the shifted equations, a contradiction. The exact fraction-free calculation is the third theorem of [ScalarGates.lean](../erk10-double-low-singletons/ScalarGates.lean).

## Two duplicates with one active seed clock: a second paid removal

There are seven distinct scored labels. If the first seed has one clock (automatic for a triple), the same first removal keeps the rows `p`, `pY/2`, `pY²/6` exact for shifts one, two and three through sizes eight, eight and seven, respectively. It removes at least one repeated physical scored slot, so the retained prefix has at most one repeat. It has at most seven distinct scored clocks. Its new seed is null through size seven, so every grouped mass is again zero. The last-support argument makes it nonzero, hence there must be a genuine remaining repeated pair and this seed is supported wholly on that pair. Apply the paid removal again at its live last index. The resulting accumulated row `p` and its reflected companions `pY/2`, `pY²/6` all pay through size seven. No equality of individual triple rows was required.

All remaining scored clocks are distinct. The second removal retains at most eleven original physical rows. If at most ten suffice, there are at most six scored clocks; the seed at size seven, null through size six, would be zero by its six scalar moments, again contradicting its last active coordinate. Thus there are exactly eleven retained rows, seven distinct scored clocks and a live last weight (otherwise truncate one more time for the same contradiction). This argument explicitly allows arbitrary zero original weights and any earlier repeated chronology; if the second repeated partner was not late enough, it is ruled out by earned support rather than assumed away.

Now `v₀` is the same degree-five product on the first five scored clocks, corrected on the rough rows, but its literal tail has just two coordinates. Let their reflected clocks be `y₀,y₁`, and write `v₁=(Y−y₀)v₀` and `A v₀=α v₁`. The terminal scalar is `g=pv₁≠0`; `y₁≠0`. The first two paid one-clock words give `(pY/2)v₀=α g` and `(pY²/6)v₀=α y₁g/2`. Thus the first-clock readings of the second and third shifted rows give, after clearing the nonzero factor `y₁g` where needed,

```
2 y₀ α + y₁ = 3 α y₁,
3 y₀ α + y₁ = 4 α y₁.
```

Both tests are at literal rooted size seven. The first makes `α` live, and subtraction gives `y₀=y₁`, contrary to the two distinct scored clocks. `OneBand.lean` checks this final scalar cancellation.

## Two duplicates with both seed clocks: causal donor substitution

If the two-pair seed has nonzero contrast at both distinct clocks `t,u`, it lies in the span of the two literal pair differences `D_t,D_u`: its grouped masses are zero as before. The mixed seed `σ` is null through size eight and `σ C` is null through size seven. The combinations `σ(C-u)` and `σ(C-t)`, with distinct `t,u`, isolate each individual pair difference through size seven, with a nonzero multiplier. Thus the two stages in each pair have identical actual normalized rooted columns through size seven. No individual size-eight equality is asserted or needed.

Delete the **later** row of each pair, replacing all later incoming taps to it by taps with the same total coefficient to its earlier physical partner, and pool the two output weights there. This is not a truncation assumption. It is valid even for interleaved or separated occurrences. Strictness is preserved since every replaced predecessor is redirected to an earlier retained predecessor. Row sums, and hence every retained physical clock, are unchanged. Induct on tree size: for a child of size at most seven, its retained numerical profile agrees by induction, and every removed donor has its original profile value equal to the retained partner. Therefore its actual incoming linear read at every retained receiver is unchanged. Products of these reads prove equality of the retained numerical rooted columns through size eight. Each of the three reflected output rows has unchanged profile reads through size seven after pooling, since the pair clocks agree and the pair profiles agree through seven. The earlier scored low clocks are distinct, so only appended rows were removed; the exact four rough-coordinate pure span and the low head remain on the reduced tableau.

This gives a literal eleven-row strict tableau with seven distinct scored clocks and simultaneous exact `p`, `pY/2`, `pY²/6` through size seven. Its last active weight must be at its physical last row, or the seed at effective size seven is again supported on at most six scalar labels and is zero, contrary to its terminal read. The same two-slot, one-advance contradiction then applies. This closes the genuinely mixed two-pair case without asking `σ C` to pay size eight or asking either individual pair to agree there.

## Replay

Run `lean OneBand.lean` on the repository's pinned Lean/Mathlib (4.36.0), `sha256sum -c SHA256SUMS`, and the upstream singleton replay. The analytic chronological compression and support proof is stated here; the Lean files certify the terminal scalar identities, not the complete chart theorem.
