# Opposite-leading residue pilot

This is exact arithmetic and a proposed compact proof route, not
a Lean-native integrality theorem. The actual symbolic S has
opposite-variable degree at most 18; its coefficient at V^18,
reduced at U=559 modulo 1031, is L(g). All nineteen pinned
tensor blocks produce L directly, of degree 42 with constant 48,
leading 79, and L(1)=405. The independent previous raw convention
gives exactly 821 L.

Use the previously checked literal archive functions again, but
instead of expanding V-polynomials, keep a degree cap d and the
coefficient at that cap. Under addition align caps by zero-padding;
under multiplication add caps and multiply the indicated
coefficients. This calculation is valid even when the top
coefficient vanishes. All retained coefficients may lie in the
small quotient F_1031[g]/L.

The four raw cofactors have caps 18. The first three incidence
rows have caps 92,92,164, so the omitted-row raw I3 cap is 348.
At g=1 all four cofactor top coefficients agree with the finite
receipt after multiplying by the common guard's degree-six
coefficient 176. For I3, the top coefficient is
585·176^16=409 modulo 1031. The quotient-ring calculation at
symbolic g gives a polynomial remainder H of the raw I3
coefficient, and the attached exact Bézout witness proves H and
L coprime. An additional all-four diagnostic agrees.

After a native coefficient-read transfer to the **actual** raw
incidence (still needed), this would show that whenever g is
integral at the chosen place, the original opposite ratio V is
integral: otherwise multiply each polynomial equation by a
sufficient power of V^{-1} and reduce. The two leading
coefficients L and H would have to vanish at the same reduced g.
This does not pay g's integrality, g's reciprocal integrality,
or any final local exclusion.

    sha256sum -c SHA256SUMS
    python3 -B leading.py --repo "$MAIN" | cmp - receipt.json

All inputs are fetched from pinned local Git objects; no dense
polynomial expansion, external numeric package or Lean build is
used. The calculation stores only small leading/Bezout polynomials,
not repeated source coefficient tables or sampled grids.
