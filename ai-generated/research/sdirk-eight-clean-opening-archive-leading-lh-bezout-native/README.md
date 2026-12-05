# Native Bézout identity for the opposite-leading receipts

This is the **receipt-level** arithmetic gate for the two finite
univariate polynomials L and H in diagonal g, at U=559 over F1031.
The previous exact arithmetic packets found lengths 43 and 523
for L and H respectively. This packet verifies the full integer
identity

    A L + B H = 1031 K + 1.

The numerical check uses the existing sound integer packing theorem
with 32-coefficient blocks. The exact L1 bound is 21,427,085,360,
strictly below the positive radix 2^36. Thus the checked integer
identity proves the scalar Bézout identity in every commutative ring
where 1031=0. In particular the two receipts have no common zero in
any nontrivial characteristic-1031 ring, including arbitrary residue
extensions.

Main theorems in the existing CleanOpening.LeadingLHSection namespace:
`lh_bezout_check`, `receipt_lh_bezout`, and `receipt_lh_no_common_root`.
The first is a kernel `decide` check with a local recursion limit
2048 only; heartbeat is default. All four modules passed stock
Lean 4.36.0, zero diagnostics, one serial compiler, capped at
30 seconds and 3 GiB per source. The exact three-declaration audit
uses only propext and Quot.sound.

This does **not** yet identify L or H with the actual coefficients
of the original archive equations, establish the full H grid, imply
diagonal/opposite-opening integrality, or exclude a tableau.

The two generators read the SHA-pinned public arithmetic receipts
at `7892cd1665b24728745f9cf94c738708838fff56`. They regenerate
both new data modules byte for byte. The second generator reconstructs
the whole quotient and full Bézout multipliers from the earlier
remainder certificate, checks the recorded quotient/multiplier hashes,
and emits only the new witnesses; no duplicate L/H table is included.

The proof imports four previously validated canonical modules, all in
public parent `829520b596858d8c833821510a765a829fb55c59`. Their exact
twenty object files are selected by source- and lock-pinned replay.
No Q/H interpolation ancestor is needed for this arithmetic gate.

Replay against any overlay containing those exact verified artifacts:

```sh
python -B replay.py --repo "$REPO" --ancestor "$VERIFIED" \
  --lean "$LEAN" --library-root "$REPO/.lake/packages" \
  --output "$FRESH"
```

Use `--verify-only` in place of `--output` to validate exact source,
generator, lock and ancestor object pins without invoking Lean.
