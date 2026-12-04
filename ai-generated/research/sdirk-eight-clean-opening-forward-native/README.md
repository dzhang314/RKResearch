# Actual forward accelerator and the undivided fifth-stage gate

All statements refer to the original nine-edge SDIRK8 frame with
ordinary order eight and common nonzero diagonal.

The first strict follower and the marked accelerator that vanishes
at the physical fourth stage both start at zero-based level four.
Pairing either with two further strict steps and the same actual
opposite head gives the undivided fifth-stage identity

    W (c4-c3) H4 = T (NH)4.

The scalar W is the genuine three-hop coupling. Its nonzero assertion
is stated separately with the two original head pivots. The identity
itself neither needs that assertion nor divides by the numerator T,
or by any original clock difference.

On the separate clean source-only chart, write X=c/g, u for the
normalized forward opening, q for the literal source singleton, and
T_+(X)=(X-1-u)(X-1-2u)/(2u^2). When beta(u)=0, the normalized
accelerator and follower obey the exact identities

    H_i = k (T_+(X_i)-q_i),
    (nH)_i = k ((JT_+-T_+)(X_i)-epsilon n_i0) for i not the source.

Here k=feed(u)=4u is nonzero and epsilon=1-1/(6u^2) is nonzero. J is
formal integration from zero. The follower is identically zero
before zero-based level four by strict chronology. No opposite beta,
rank, or nodal nonvanishing is used. This packet does not join the
complete four-row incidence or exclude the chart.

## Replay

Lean 4.36.0. Reuse the pinned public P31 cold tree and the independently
rebuilt clean-opening support, quadratic, and signed incidence objects.
Build all three new sources and match the exact seven-declaration audit.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-forward
