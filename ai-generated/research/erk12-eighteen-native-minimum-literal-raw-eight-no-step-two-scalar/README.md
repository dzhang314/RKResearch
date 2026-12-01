# No-step-two scalar moment contradiction

A standalone characteristic-independent field calculation with
explicit input equalities. Two normalized clock pools provide
first and second shifted moments, two h-kernel reads, and a true
rank-one minor between their K and quartic-seed masses. Selected
same-clock weight ratios account for arbitrary q,p membership
of the r-pool. The adjusted pair is proportional to the second
pool because the penultimate h denominator and chosen K pivot
are nonzero. Adjustment of all three moments gives the exact
confluent residual a^2*(a-z)^2, so the clocks coincide. No
numeric root-separation premise or real sign/positivity is used.

DERIVATION.md is the separate offline map of how the original
cut-12 no-step-two chart could pay these premises. This module
does not assert that actual ingress or exclude any cut by itself.
check-adjusted.py is independent exact SymPy arithmetic; it is
optional and not part of Lean trust.

Pinned worker Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The only imports are Mathlib.Algebra.Field.Basic and
Mathlib.Tactic.Ring. With exact Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    python3 check-adjusted.py
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12RawEightTwoFreshNoStepTwoScalar.olean" \
      ERK12RawEightTwoFreshNoStepTwoScalar.lean

Both outputs print [propext, Classical.choice, Quot.sound].
Worker wall 1.925 s.
