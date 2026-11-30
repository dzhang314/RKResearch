# Native four-live-clock strict SDIRK7 exclusion: live zero-tap rear

`no_actual_four_live_rear_Z_of_replays` closes both actual fronts
for original `HasOrder 7`, lower triangularity, a nonzero common
diagonal and at most four nonzero-weight physical clock labels.
The remaining literal inputs are b₅ ≠ 0 (zero-based) and the actual
`RearZeroPhase`. It assumes no cubic hiding, clock separation,
sign restriction, or algebraic leader.

With a,b,c,d the descending literal coefficients of D(z,v), the
rear Z condition has DD(z,v,2−v) = a v² − 2a v + 4a+2b+c. The exact
combination

    a D − (a v + b + 2a) DD = 80 F₉(z)

is independent of v. It pays all actual F₉ roots without division by
a or any other coefficient and without passing to a v tower. The
literal rear Z crossing bank is exactly the constant zero phase
profile; it does not depend on which actual rear spacing gave that
vanishing. The original front Z uses the existing ZZ obstruction.
For front A, the sole exact arithmetic case uses the complete
integral monic ring at Y = 83z with relation 83⁸ F₉(Y/83).

The raw Q/P are read at their exact integer scales and homogeneously
clear z by 83⁶ and 83¹⁴. The two fixed pseudo-remainders in actual
front spacing u have checked tails, and the resulting constant
A₂ B₀² − A₁ B₀ B₁ + A₀ B₁² is zero at every actual common point,
without a nonzero B₁ or generic-degree assumption. The explicit
exact inverse in the full rank-nine integer ring contradicts that
zero. No reduction of a prospective real point is used.

Native `order.txt` runs on the project Lean 4.36.0/Mathlib pin.
The Program/Data/Leaf passed on all four stock releases 4.34.1,
4.35.0, 4.36.0 and 4.37.0-rc1. The original endpoint with explicit
replays prints only propext, Classical.choice and Quot.sound;
optional compiled endpoint adds three small closed integer leaves.
This closes live rear Z only, without a new stage-bound claim.

Independent exact verification (Python 3, SymPy and python-flint):

```sh
python3 -B four-clock-rear-Z-exact9.py .. --read four-clock-rear-Z-exact9.json --lean /tmp/sdirk7-rearZ-emitted.lean
cmp /tmp/sdirk7-rearZ-emitted.lean SDIRKSevenFourClockRearZ9Data.lean
sha256sum -c manifest.sha256
```
