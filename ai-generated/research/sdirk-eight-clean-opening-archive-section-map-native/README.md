# Changing coefficients in the clean opening section

The original three-row incidence commutes with arbitrary
commutative-ring homomorphisms. Its proof reuses the existing
word-flow map and transports the original deck and rows,
without recoding their formulas. Transporting the primitive
cofactors only cancels the established common guard in a
target domain where that guard is nonzero.

The two opposite-opening polynomials now admit a literal map
of the coefficient ring: specialize g to 1 and the first
opening U to 559 modulo 1031 while retaining V as the
indeterminate. This identifies the correct target expressions;
it does not yet identify their coefficients with the finite
Bézout receipt. No numerical, algebraicity, valuation,
integrality, or stage-count claim is made here.

Public parent 95b589e0d1916051161e664ec30c72cb7690b161 pins the
replay engine and transitive source/lock closure. Direct source
and object pins are in DIRECT-IMPORTS. No ancestor source is
copied into the packet. A fresh replay reproduces all three
proof objects and the audit object byte-for-byte. The audit
checks exactly the five named transport declarations, with
only propext, Classical.choice, and Quot.sound.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_PHYSICAL" \
      --ancestor "$VERIFIED_TENSOR" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_PHYSICAL" \
      --ancestor "$VERIFIED_TENSOR" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output "$FRESH"
