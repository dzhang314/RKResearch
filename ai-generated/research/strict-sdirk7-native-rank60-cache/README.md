# Strict SDIRK7: completed rank-60 units and physical width-eight exclusion

This packet fills the two concrete degree-30 Boolean facts left explicit by the
[physical width-eight dispatcher](../strict-sdirk7-native-width8-full-dispatch/README.md).
For each choice of front phase, the affine rear read is reduced in the exact
rank-60 quotient with basis 1,u and powers 1,Y,…,Y²⁹. In the Z front, the
prime is 23 and Y=11z; in the A front the prime is 31 and Y=88z. The bottom
relation is u²=2u+1 in both. The four tests are the leading scale, affine gap
coefficient, clock/cardinal guard, and paid square, all multiplied by their
previously published explicit inverses. This is not a test of prime-field
points of a hypothetical real tableau.

The step-by-step reuse works as follows.

1. `Scalars`: check the *literal* monic relation, evaluate both original
   deflated Horner reads, reconstruct the rear gap with the supplied inverse,
   and certify the physical scale, its horizon, three scalar factors and
   the seven physical node reads.
2. `Cardinals`: check each horizon power, each omitted-node polynomial
   coefficient at all seven degrees, and each cardinal normal form.
3. `Terminal`: check the seven separations D, the two adjoint rows R and M,
   products D·W, and the seven literal squared summands. Check the four
   final inverse products in the full quotient.

The finite checks compare the **exact raw lists**, including trailing
zeros and bounds, not only their trimmed values. `CacheSound` proves all
uses of those equalities separately. In particular
`singularUnitPassed_of_composed_cache` proves the *original*
`singularUnitPassed`, not a statement substituting a new checker for the
old premise. It uses only `propext`, `Classical.choice`, and `Quot.sound`.
Each of the six closed arithmetic groups uses local `native_decide`;
`singularUnitZChecked` and `singularUnitAChecked` use exactly the three
compiler leaves for their respective phase. No cache coefficient is
accepted by assumption or unchecked lookup.

The pinned theorem `no_actual_width_eight_order_seven` starts at the
literal `HasOrder 7 A b` on `Fin 8`, lower triangularity and a common
nonzero diagonal. There is no assumption on weights, physical clocks,
or input replays. It still uses exactly 86 named compiler decision leaves
(80 upstream + these six), shown in `axioms-width-eight.txt`, in addition
to the three standard axioms. The upstream
`no_actual_width_eight_order_seven_of_replays` remains the separate
standard-axiom replay interface. Thus “unconditional” here means no extra
theorem premises, not a claim that its compiled instances are
kernel-reduced. There is no `sorryAx` or new mathematical stage bound.

## Exact replay and build

Freeze base: main at or after `b2aec80c7154e18567f3be03e61a82094c3ebe42`.
With the current directory here, `R=..` is the research directory.
From the published literal upstream Lean declarations and inverse data:

```sh
R=..
Q=$R/strict-sdirk7-native-singular-projection
U=$R/strict-sdirk7-native-singular-ghost-endpoint
T=$(mktemp -d)
python3 -B "$Q/extract-singular-spectral.py" "$Q" > "$T/projection.json"
python3 -B build-singular-cache.py "$T/projection.json" "$U/singular-spectral-units.json" \
  --lean "$T/SDIRKSevenSingularCacheData.lean"
cmp "$T/SDIRKSevenSingularCacheData.lean" SDIRKSevenSingularCacheData.lean
# Separate exact geometric replay in both full degree-30 residue components
# for each prime, checking the inverse candidates by FLINT polynomial xgcd.
python3 -B "$U/singular-spectral-units.py" "$R" "$T/projection.json" \
  --read "$U/singular-spectral-units.json"
sha256sum -c manifest.sha256
```

The cache generator needs only the standard library. The independent
residue replay additionally needs the upstream SymPy and python-flint
dependencies. The native soundness proof neither imports Python nor
relies on a trusted generator.

With the published import prefix through `SDIRKSevenSingularUnitData`
already built for the same Lean release, `stock-order.txt` gives the
portable, no-Mathlib build. The six closed jobs are deliberately separate.
For each, run `lean -j1 -M1500 -o OUT/MODULE.olean MODULE.lean` with
`OUT` and the upstream olean directory on `LEAN_PATH`. All ten portable sources passed on stock releases 4.34.1, 4.35.0,
4.36.0, and 4.37.0-rc1; see the measured serial `portable-checks.tsv`. The final
`SDIRKSevenWidthEightCompiled` uses the complete published pinned Mathlib
dispatcher instead, on Lean 4.36.0 at the project pin
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The complete incremental
order is in `order.txt`. No binary cache is part of this packet.
