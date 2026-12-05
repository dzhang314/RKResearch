# Polynomial roots at a valuation-ring unit end

Over any field with a valuation subring T, a root of a polynomial
over T is integral if its leading coefficient is a unit, by
normalizing to a monic polynomial. If the original root is
nonzero and the trailing coefficient is also a unit, then the
reciprocal is integral: the reverse polynomial has that trailing
coefficient as its leading coefficient. There is no need to
construct an explicit strict deflation by a power of the variable.

For a polynomial mapped from a coefficient ring, the degree upper
bound and a nonzero reduced coefficient at that endpoint pay the
leading unit. The exact coefficient-zero floor and a nonzero
reduced coefficient at that endpoint pay the trailing unit.
The combined theorem `unit_ends_of_section_root` transfers these
conditions to both original integrality conclusions.

This stock-only theorem does not pay the endpoint conditions of
any particular RK polynomial, infer any root is integral merely
from nonvanishing of its source polynomial, or exclude a tableau.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output "$FRESH"

Reuses the already published serial harness at its exact pinned
Git revision. No RK ancestor objects are needed. Replay checks
Lean 4.36.0 and stock input bytes; two fresh modules compile with
default settings and 30 seconds / 3 GiB per file. Both object
bytes and the five-name standard-only audit must match.
