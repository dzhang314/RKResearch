# Lean kernel check of the fixed section's Bézout receipt

The recorded univariate lists over ZMod 1031 at (g,U)=(1,559)
are coprime. The generated certificate checks an exact integer
identity with a carry polynomial of 270 entries and reduces it
modulo 1031. The packed base is 2^33; the combined L1 bound is
5,458,431,550. No native evaluator or Sage/FLINT is required.

The generator reuses the previously published exact section at
95b589e0d1916051161e664ec30c72cb7690b161. The receipt JSON and
ancestor sources are not copied here. Replay verifies the receipt,
regenerates the proof source byte-for-byte, and rebuilds the
proof and audit objects byte-for-byte. The audit records exactly
the packed check, integer Bézout identity, and coprimality of the
residue lists. Its only axioms are propext, Classical.choice, and
Quot.sound.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output "$FRESH"

This gate checks the two given lists, not their identification
with the actual tensor or original incidence, nor any resultant,
algebraicity, valuation, integrality or stage-count conclusion.
