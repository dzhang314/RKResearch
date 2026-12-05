# Signed integer radix prefix certificates

For ascending integer coefficient lists p,q, write E(p,B) for Horner evaluation at radix B, and norm(p) for the sum of absolute coefficient values. If

    norm(p)+norm(q) < B
    B^m divides E(p,B)-E(q,B),

then the first m coefficients of p and q agree, using the convention of zero coefficients outside a list. No restriction on the higher coefficients or degree is needed.

The proof applies the integer norm bound to p-q. Its constant coefficient is divisible by B and has magnitude less than B, so it is zero. Since B is positive, cancellation transfers the divisibility condition to the tail at exponent m-1, and induction pays all requested prefix digits. The exact strict bound excludes hidden signed carries; a congruence alone is not sufficient.

The reusable Lean theorems are `packed_prefix_zero` and `packed_prefix_eq`; both depend only on propext and Quot.sound. This is a generic integer polynomial-list result, not an SDIRK-specific mixed-coefficient or valuation conclusion.

## Replay

    python3 -B replay.py --repo REPO --lean LEAN4_36 \
      --library-root REPO/.lake/packages --output EMPTY_OUT

The fresh replay builds the two exact public source parents at pinned revision 2485ab5e, then the two new sources, serially under the pinned 30s/3GiB resource checker. All 20 object artifact hashes and the exact two-name audit are checked. No older source bytes are copied into this packet. The verify-only flag checks source/stock/manifest pins without invoking Lean. This seal records the clean worker checks after workspace recovery, not a claim to have independently replayed the much larger historical SDIRK closure.
