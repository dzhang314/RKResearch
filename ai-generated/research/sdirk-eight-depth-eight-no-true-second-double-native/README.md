# A singleton first height forces a singleton second height

Let a lower triangular ordinary order-eight tableau over a characteristic-zero field have at most ten stages and common diagonal `g ≠ 0`. Heights are the greatest lengths of actual strict incoming dependency paths. At any bounded depth, if the source and height-one level are singletons and the true second level occurs, that second level contains exactly one physical stage. Individual output weights can vanish. This is an end-to-end native version of the ordinary single-first case of [the earlier signed-free source argument](../sdirk-eight-saturated-first-two-heights/README.md).

Let `t = c₁−g` be the shifted clock at the height-one stage (label 1 here denotes its height). At each height-two stage the shifted clock is `2t` and the two strict taps from the height-one stage and the source are respectively

```
E = 4tg² − (g²+2gt−t²)(2g−t)
v = 2g²t(3t−2g)/E,     2t−v.
```

The true source and height-one rows ensure `t ≠ 0`. The original cubic defect identity gives the *undivided* equation `vE = 2g²t(3t−2g)`. If E were zero, then `3t=2g`, where `27E=4g³ ≠ 0`. Thus division by E is earned. Since a two-edge path really arrives, its unique height-one tap v is nonzero, so `3t ≠ 2g` as well. The skip tap `2t−v` need not be nonzero. Two height-two rows would now have identical entire strict rows, contradicting separation by the saturated true rooted-stage space.

At **exact depth eight**, apply the [one-off-walk row theorem](../sdirk-eight-depth-eight-true-extra-height-interval-native/README.md). The unique doubled *incoming* height must be **1, 3, 4, 5, 6, or 7**. Height 2 as an arbitrary admissible retimed level is not excluded by this result. The true reverse-height and nine-edge alternatives are separate; no unrestricted numerical bound changes.

Lean endpoints: `CubicReads.actual_two_taps`, `CubicReads.singleton_second_rows`, `DepthEight.Frame.incoming_ne_two`, and `DepthEight.incoming_layouts`. The nine public-import results use only standard axioms on Lean 4.36.0. Independent exact control uses the original four-row matrices and two independent arbitrary child taps and skip coefficients.

```sh
python3 -Bu direct.py | cmp - direct-exact.txt
python3 -Bu replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -Bu replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > actual.txt
cmp actual.txt native-exact.txt
```
