# Exact rank-18 terminal-ghost certificate for strict SDIRK7

This independently replays the exact arithmetic for the remaining
fully hidden physical mask {0,1,2,5}, in zero-based physical indices.
It also covers every front-A/rear-G four-live-label chart with the
same contacts, whether or not the cubic plane is hidden.
It is **not a native HasOrder wrapper**.

For a nonzero common diagonal γ write z = 1/γ, and let u,v be the
literal front/rear first spacings. In rear G the physical index 5 has
zero weight. The actual suffix gives j(v) = v³ − 4v² − v + 2 = 0.
Degree-six quadrature on at most four nonzero-weight labels and the
true final two live clocks give D(z,v) = 0. The native premises are
`actual_terminal_ghost_phase`, `actual_four_clock_rear_cuts`, and
`actual_terminal_ghost_contacts`. The last in front A pays the
literal pivot-free scalar Q = P = 0 with the true rear G bank. There
is no reverse-method ordinary order assumption or extra live weight.

Set L = −8 and Y = Lz. The coefficient of z⁶ in the literal Legendre
determinant D is the constant L. The two integral monic relations
are j(v) = 0 and L⁵ D(Y/L,v) = 0. They have the complete rank-18
power basis Yⁱ vᵏ (0 ≤ i < 6, 0 ≤ k < 3). No variable leader is
inverted and no conjugate is removed.

The raw integer crossing scales are Qraw = (5040 × 36 × 4) Q and
Praw = (5040³ × 36 × 4³) P. After homogeneous scaling the polynomials
passed to the computation are L⁶ Qraw(Y/L,u,v) and
L¹⁴ Praw(Y/L,u,v). Their prescribed degrees in u are 3 and 9.
The two fixed pseudo-remainders A = prem(P,Q) and B = prem(Q,A)
have degrees 2 and 1 in u, respectively. They must both vanish at
an actual common zero of Q,P, even with a specialized leading drop.
Writing A = A₀ + A₁u + A₂u² and B = B₀ + B₁u gives the necessary
contact C = A₂ B₀² − A₁ B₀ B₁ + A₀ B₁² = 0 by substituting B₀ = −u B₁.
This includes B₁ = 0 without any cancellation.

The exact integer receipt checks every entry of W C = N in the
monic basis, with a nonzero 2,143-digit integer N. Every hypothetical
characteristic-zero realization evaluates the integral relations and
would give 0 = N. The separate mod-13 check verifies an independent
inverse of C across the whole rank-18 algebra, whose z components
have degrees 1,2,3 over the irreducible cubic residue field. This
second route is not needed for the exact logical lift.

Replay from this directory with Python 3, SymPy, and python-flint:

```sh
python3 -B four-clock-final-G-exact.py .. --read four-clock-final-G-exact.json
python3 -B four-clock-final-G-replay.py .. --read four-clock-final-G-replay.json
sha256sum -c manifest.sha256
```

The exact checker can regenerate the receipt using `--write`.
Its verification path multiplies the supplied witness directly
without solving the integer linear system again.
