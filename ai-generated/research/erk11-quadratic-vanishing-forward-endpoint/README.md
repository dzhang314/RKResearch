# The vanishing-forward quadratic continuation has no real tableau

**Result.** In the maximal all-live rank-two nonhalf \(N=10\)
chart with seven distinct active clean clocks, the quadratic
subcase in which the specific forward residual
\(f=A(C^2U)-\mathcal I(X^2Q)(C)\) vanishes in the effective
quotient is impossible over the reals. This is the subcase
previously reduced to [twenty scalar continuations](../erk11-nonhalf-five-clean-vanishing-forward/README.md).
The nonzero-forward subcase and the overall real ERK11 interval
17–18 remain open.

By the [literal eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md),
the six early carrier clocks being distinct from the four late
carrier clocks rules out a carrier at row 11. The last early
physical clean \(v\) therefore occupies row 11, and its seven
clean labels being distinct forces \(v=c_{12}=1-ty\).
This is an equality between different physical stage types, not
an assumed violation of the clean-clock separation.

The inherited forward-vanishing parametrization gives
\[
  r=(k+150/k-20)/6,\quad y=4-k/10-25/k,\quad
  t=2+15y/[2(6r-10)] .
\]
Its two remaining clean labels solve
\(X^2-\sigma(k)X+\tau(k)=0\), using the actual live two-charge
pivot in its hull reconstruction. In particular the necessary
relation on the newly forced value \(v_0=1-ty\) is
\[
             v_0^2-\sigma(k)v_0+\tau(k)=0 .
\]
The prior origin–adjoint Gram gate does **not** require the
particular forward vector to be nonzero; it uses the intrinsic
pure quotient line. Its exact norm numerator \(N(k)\) has
degree 276 and must vanish.

The rational FLINT replay reconstructs both equations.
The forced-value hull numerator has degree 28 and its exact
gcd with \(N\) is 1. The reconstruction divisions are the
inherited actual guards \(k\ne0\), \(6r-10\ne0\), and the
nonzero actual two-site Hankel determinant. It also checks
that the reduced forced-value denominator is coprime to \(N\).
No isolation, rounding, choice between \(u\) and \(v\), or new
arithmetic-domain transfer is needed. This eliminates the entire
forward-vanishing real branch, not just a numerical sample of the
previous twenty widths.

Run `python replay.py` with Python FLINT 0.9.0 and assertions
active, with the old vanishing-forward packet as a sibling.
The inherited scalar identities and exact endpoint-clock factor
are checked in their respective Lean files. The new 28/276 gcd
is an exact rational certificate and is not claimed to be native Lean.
