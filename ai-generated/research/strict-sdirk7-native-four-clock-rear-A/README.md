# Native four-live-clock strict SDIRK7 exclusion: live arithmetic rear

The checked theorem `no_actual_four_live_rear_A_of_replays` closes
both actual front phases from original `HasOrder 7 A b`, lower
triangularity, a nonzero common diagonal, and a cover of at most four
distinct nonzero-weight physical clocks. The remaining physical
premise `RearTapGuard γ A b true` is exactly live physical weight
b₅ and a nonzero reflected near tap, i.e. the actual rear A branch
(zero-based weights). No cubic hiding, extra sign, clock ordering,
real-root selection, or algebraic leader is assumed. The separate
`actual_four_clock_rear_A_affine_leader_of_replay` earns the exact
affine rear leader R₁ ≠ 0 at the same actual point.

## Literal projection and normalization

Write a,b,c,d for the descending literal coefficients of D(z,v).
The actual arithmetic suffix pays D = 0 and E = DD(z,v,2v) = 0,
where E = 7a v² + 3b v + c. The physically earned a ≠ 0 is provided
by the prior paid cubic Legendre square, not an assumed resultant
degree. Subtracting a v E from 7a D and using the guard gives
4b v² + 6c v + 7d = 0. Combining this with E gives

    R₀ + v R₁ = 0,    R₀ = 49ad − 4bc,    R₁ = 42ac − 12b².

The division-free polynomial 7a R₀² − 3b R₀R₁ + c R₁² factors
as 21952000 (z−2) (z²−10z+10)² F₁₆(z). The two extra factors
are excluded by the actual a ≠ 0; none of the true F₁₆ evaluations
is discarded. The explicit leading coefficient of F₁₆ is 157.

Set L = 157, Y = Lz. The integral degree-16 quotient uses the monic
polynomial L¹⁵ F₁₆(Y/L). In this same quotient the native program
binds N = −L⁹ R₀(z)/80 and B = L⁹ R₁(z)/80. These are integer
coefficient lists. The actual first rear spacing satisfies N = Bv
without division. The first exact integer certificate also earns
B ≠ 0 and hence the genuine affine read. The physical Q/P logic
does not require dividing by B: each of the three rear-bank
coefficients is homogenized at degree three in (N,B).
The exact clearings against raw Q/P are therefore L⁶ B³ and
L¹⁴ B⁹. Raw Q/P retain the earlier 5040 × 36 × 4 and
5040³ × 36 × 4³ scales against the mathematical crossings.

For front Z the exact raw Q alone has an inverse up to a nonzero
integer in the full ring. For front A the two fixed pseudo-steps in
front gap u are the same division-free pattern as in terminal G.
Their tails vanish above degrees two and one, and the constant
A₂ B₀² − A₁ B₀ B₁ + A₀ B₁² computed from their coefficients is a
unit up to a nonzero integer in the exact same rank-16 ring. Here
B₀,B₁ mean the second pseudo-remainder coefficients, not the rear
spacing denominator. The polynomial must vanish at a true Q/P
common zero even when this second leader vanishes. No generic
division or root selection occurs in the argument.

## Reproducibility and axiom boundary

Run from this directory with Python 3, SymPy, python-flint:

```sh
python3 -B four-clock-rear-A-exact16.py .. --read four-clock-rear-A-exact16.json --lean /tmp/sdirk7-rearA-emitted.lean
cmp /tmp/sdirk7-rearA-emitted.lean SDIRKSevenFourClockRearA16Data.lean
sha256sum -c manifest.sha256
```

The verification path checks the literal inverse products without
solving the matrix again. The integer norm sizes are 75, 228 and
8747 decimal digits. The arithmetic source uses decimal strings
only to avoid a parser limit; the closed replay multiplies every
coefficient. The new Program, Data and Leaf pass on stock Lean
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1 (the new leaf takes about
a second). The standard-only actual theorem has explicit receipts
and only propext, Classical.choice, Quot.sound; the optional
closed wrapper adds five named finite compiler leaves, isolated in
`SDIRKSevenFourClockRearA16Leaf`. Native order in `order.txt` uses the
project Lean 4.36.0/Mathlib pin, prior all-phase leader, and small
homogeneous program from the public terminal-G packet. This is
scoped to live rear A, not a new stage bound.
