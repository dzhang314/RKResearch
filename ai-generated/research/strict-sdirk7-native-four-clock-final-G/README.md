# Native terminal-ghost exclusion for four live clocks

`no_actual_four_live_final_G_of_replays` excludes *both* literal front
phases with an actual terminal ghost at physical index 5, given a
cover of at most four distinct nonzero-weight clocks. It starts from
the original ordinary `HasOrder 7 A b`, lower triangularity, and
a common nonzero diagonal on Fin 8. No hidden-plane assumption,
other weight mask, leading coefficient, near-tap guard, or reverse
order condition is added. It therefore subsumes the specific fully
hidden mask {0,1,2,5}. This result does not touch live rear Z/A or
claim a new stage bound.

The front Z case uses its prior separately checked Z/G certificate.
The front A case uses literally D(z,v) = j(v) = Q = P = 0. The exact
rank-18 integral certificate is documented and independently
replayed in [the exact G packet](../strict-sdirk7-four-clock-G-integer-unit/README.md).
The native tower reads Y = −8z with the same monic degree-six D
and cubic j without assuming any integrality of an actual tableau.
The raw crossings are homogeneously cleared at degrees six and
fourteen by the fixed integer −8. No actual entry is divided by
a leading coefficient.

The pure division-free Q/P pseudo-steps establish that their two
literal remainders vanish at the actual u, after checking their
tails of degrees above two and one. The derived constant
A₂ B₀² − A₁ B₀ B₁ + A₀ B₁² vanishes also at B₁ = 0. Multiplication by
its explicit integer tower weight gives a nonzero integer N and
closes the branch. There is no finite-field extrapolation; the
additional mod-13 check in the exact packet is independent.

The standard-only theorem has explicit replay hypotheses and
prints only propext, Classical.choice and Quot.sound. Optional
`no_actual_four_live_final_G` adds the exact three small G compiler
leaves (degree-tail, integer inverse, nonzero integer), plus the
existing Z/G compiler leaf. The standalone Program, Data and Leaf
compiled on stock 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The
actual source modules use the project Lean 4.36.0/Mathlib pin.

Use `order.txt` for native build order. External native dependencies
include the prior four-clock GZ ingress, pseudo-program/soundness,
the public singular projection's coefficient decoder, and
the public square-tape maps. From this directory the independent
exact source check is:

```sh
p=../strict-sdirk7-four-clock-G-integer-unit
python3 -B "$p/four-clock-final-G-exact.py" .. --read "$p/four-clock-final-G-exact.json" --lean /tmp/sdirk7-G-emitted.lean
cmp /tmp/sdirk7-G-emitted.lean SDIRKSevenFourClockFinalGData.lean
sha256sum -c manifest.sha256
```
