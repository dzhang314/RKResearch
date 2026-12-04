# The common strict quadratic-hop identity

The two opening directions of an actual SDIRK tableau use dimensionful
strict operators. Divide the operator and shift by the nonzero common
diagonal g. The seed and centered cubic survive; the normalized
quadratic defect is the original defect divided by g^2, and the
normalized accelerated feature is the original feature divided by g^5.

Independently, for any linear strict operator n, shift h, and seed z
satisfying the centered cubic equation, write x=1+h and denote the
actual quadratic defect by q. With T=t0+t1*x+t2*x^2, the literal step
of T(x)z is

    n(T(x)z) = (JT-T)(x)z + [t1/2+t2(1+x)/3]q + (t2/3)nq,

where J is formal integration from zero. The proof is linear
combination of the seed, quadratic defect, and centered cubic laws.
No initial-factor, calibration, support, or output-weight condition
occurs in this identity. There is no SDIRK stage-count bound here.

## Replay

Lean 4.36.0, with the P31 public cold ancestors and the independently
rebuilt clean-opening original-support packet. The three new modules
and the five-declaration audit are reproduced from source.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-quadratic
