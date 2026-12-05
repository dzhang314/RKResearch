# Read the coefficient of an integral word at its prescribed cap

A homogeneous marked pair is assigned any upper bound on both
coordinate polynomial degrees; a hop has cap zero and the
diagonal is a constant polynomial. The full word's cap is the
sum of these assigned bounds. The existing integral word
recurrence has degree at most this sum, and its coefficient at
that cap is exactly its ordinary evaluation over the base ring
with each marked pair replaced by the coefficients of both
coordinates at the assigned local cap.

The theorem `IntegralWord.CapLead.flow_top` holds over any
commutative ring, including zero divisors. It does not assume
that any top coefficient is nonzero or that a degree bound is
attained. It reuses the polynomial product coefficient rule
at two assigned degree caps. The concatenation lemmas make
the caps and their proof obligations compositional.

No specific signed tail, archive incidence, numerical residue
or original tableau is part of this generic packet.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output "$FRESH"

Replay pins only sixteen previously verified project modules
and eighty object files, then rebuilds the single proof module
and three-name standard-only audit with Lean 4.36.0 defaults,
30 seconds and 3 GiB per source.
