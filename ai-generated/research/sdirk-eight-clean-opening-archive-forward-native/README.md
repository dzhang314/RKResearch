# Homogeneous archive forward coefficients

The archived quadratic, cubic, epsilon, and fifth numerator are
defined over a commutative ring. Over a characteristic-zero field,
a clock pair n=q X gives the exact scalings

    T_archive = q^2 T(X),   P6_archive = 6 q^3 P(X),
    epsilon_archive(forwardCoefficients u) = 6 epsilon_forward(u).

With a second clock pair an=ad A, the archived fifth numerator is

    6 ad q^3 [tn P(X) - td (X-A) T(X)].

No clock-pair or fifth-pair coordinate must be nonzero. These are
necessary homogeneous identities; the common incidence-row scaling
and matching of archived coordinates to actual cofactor pairs are
separate steps.

## Replay

Lean 4.36.0. Reuse P31 and the independently rebuilt forward
ancestor chain. Only the two new sources are compiled.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --ancestor "$CLEAN_FORWARD" --source-checkout "$MAIN/ai-generated/lean"         --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output /tmp/fresh-clean-archive-forward
