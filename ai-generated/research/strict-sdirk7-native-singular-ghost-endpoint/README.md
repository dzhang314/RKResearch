# Native strict SDIRK7 singular-front exclusion from finite-unit receipts

`no_actual_singular_ghost_of_replays` is the standard-axiom structural
join of the complete singular-front exclusion. Its mathematical inputs
are the *original* ordinary `HasOrder 7 A b`, a lower-triangular eight-stage
matrix with nonzero common diagonal, the already established invisible
weighted quadratic seed and zero first weight, and actual front κ = 0.
The finite-check premises are explicit `SingularGhostAllReplays`.
There is no assumed live suffix, nonzero rear κ, middle scale, distinct
clock or variable leading coefficient. This does not itself give the
whole zero-weight result: the upstream visible-ghost proof is needed
to earn the invisible seed and first zero, and the genuinely nonsingular
fully hidden case has separate coverage.

## Exact whole-ring read

The adjacent native projection gives f₃₀(z) = 0 and literal
B₀(z,u) + v B₁(z,u) = 0, after removing only paid powers of z ≠ 0.
The exact projected leading integer L is 11 or 88. Use the two integral
monic relations u² = 2u + 1 and a monic degree-30 equation in Y = Lz.
The latter is L²⁹ f₃₀(Y/L) so it is polynomial over the integral
quadratic coefficient ring. There are sixty basis coordinates. The
typed residue quotient is the reduction of these same two monic
relations, not a list of isolated geometric roots. Both exact incoming
coordinates may be arbitrary in a characteristic-zero field; neither
is required to have good reduction.

In the literal quotient modulo 23 (front Z) or 31 (front A), checks
show four products equal one: L times its explicit inverse, B₁ times
its explicit inverse, the actual guard product times its inverse, and
the physical square gate times its inverse. The whole rank-60 normal
form is checked in each case; the separate FLINT replay independently
checks the two split u components and their complete degree-30
quotients by extended gcd. In front Z each u branch has one irreducible
degree-30 z factor; in A the inventories are 1,6,23 and 3,12,15.
The exact characteristic-zero consequence uses the norm of a lift of
a residue unit, not an extrapolation from a search over finite-stage
realizations.

At the checked inverse of B₁, the residue tape reads v = −B₀/B₁.
The native `JointFraction` argument earns B₁ ≠ 0 at the exact point
before using that same fraction. The nonzero guard product is
the actual middle scale multiplied by κ(v) and all seven (rescaled)
cardinal means Wᵢ. The actual quadrature identity Wᵢ = Dᵢ bᵢ
then earns every remaining live weight, including at possibly
repeated clocks; no clock division is used to check that identity.
The actual square is paid in the original order contract. The
integer tape scales its two head values by 2 and its cardinal values
by 420, so its square value is precisely 4 × 420¹² times the true
fraction-free square, with the same physical clock scale. This
value is forced zero by the actual stage reads and nonzero by the
finite-unit transfer.

## Independent exact replay and native proof

With Python 3, SymPy, and python-flint installed:

```sh
p=../strict-sdirk7-native-singular-projection
python3 -B "$p/extract-singular-spectral.py" "$p" > /tmp/sdirk7-projection.json
python3 -B singular-spectral-units.py .. /tmp/sdirk7-projection.json --read singular-spectral-units.json
sha256sum -c manifest.sha256
```

Use `--lean PATH` to emit the literal new witness arrays; they match
`SDIRKSevenSingularUnitData.lean`. Native source order is in
`order.txt`; it uses the published Mathlib pin and Lean 4.36.0. The
new standard-only ingress, residue/tape soundness and endpoint all
compiled. This standalone packet intentionally supplies conditional
native statements, not compiler-axiom proofs of the concrete
closed unit Boolean. Independent arithmetic verification is provided
by the exact replay above. The optional closed compiler leaf is
separately time-boxed.
