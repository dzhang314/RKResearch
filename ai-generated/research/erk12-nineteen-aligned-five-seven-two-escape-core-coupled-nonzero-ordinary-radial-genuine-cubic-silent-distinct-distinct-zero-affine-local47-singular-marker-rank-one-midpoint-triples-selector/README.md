# Held midpoint rank-one support check on the original triples

**Held source, no execution.** This is one fixed-line test from the [nonzero-rank fixed-line theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-nonzero-rank-fixed-lines/README.md): the canonical common matrix is nonzero, the primitive marker is off-filled singular, and its one-root complement is the fixed midpoint \(Z=1/2\). The test uses only the stored three modular \( (11,2)\) triples. It does not reconstruct the canonical \(F\) or original head model, form old rank minors, revisit the \(h_{13}\) site, solve a clock or consider a different marker. A verified empty result would exclude only this actual rank-one midpoint line in the shared paid affine chart. A nonempty or incomplete result is not a lift or exclusion. Unrestricted real ERK12 is **19–20**.

## 1. Exact input and midpoint reads

Verify the [canonical global coefficient receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt) and its ledger. Parse only its complete 324-byte \(\texttt{TRIPLES}\) payload in the literal order \(A,B_1,B_2\), followed by \(\Delta,U,V\), \(r^0,r^1,r^2\), and increasing powers of \(T\) through 11. The coefficients are global, not reduced modulo \(\texttt{BASE}\) or any \(\texttt{TRI}\) block: no earlier rank-zero or \(h_{13}\) deflation is imposed on this nonzero-rank test. In addition to the byte checks, require the three global pivot scalar associations in the recorded sign convention.

The common multiplier on this line is a nonzero scalar times \(\ell=\bar D/(Z-1/2)\). Recompute that monic division and the five read values \(2,4,44,45,1\). The three necessary equations are therefore
\[
        E_0=2\Delta_A-45U_A-V_A,\quad
        E_1=4\Delta_{B_1}-45U_{B_1}-V_{B_1},\quad
        E_2=44\Delta_{B_2}-45U_{B_2}-V_{B_2},
\]
using the full residue polynomials. These identities keep the exact characteristic-zero recovery guards, but require no evaluated pivot unit, no old ratio of unit residue, no integral old square, and no division by a reduced clock gap. They use neither of the matched-clock residue alternatives.

## 2. Projection and its caveats

Take any nonzero \(r\)-constant equation as a scale polynomial. The three coefficient rows on \((1,r,r^2)\) also give a necessary determinant of degree at most 33. For any pair of true positive generic \(r\)-degrees \(m,n\le2\), take the determinant of the \(m+n\) shifted coefficient vectors, of degree at most \(11(m+n)\le44\). This is the fixed-degree Sylvester determinant in an ascending convention; its sign is irrelevant. At an actual finite \(r\) root the evaluated power vector \((1,r,\ldots,r^{m+n-1})\) is a nonzero null vector, even if one or both leading coefficients become zero in that specialization. The same holds for the three-row determinant. Thus the gcd of the **nonzero** projections is necessary; zero projections carry no information. If there are no nonzero projections the selector stops OPEN. In fact either all rows vanish, or their span over \(\mathbb F_{47}(T)\) has dimension at most two; every independent pair has zero resultant and a common \(r\) root, also common to the span. No horizontal common factor is discarded in such a case.

Saturate this one scale gcd by the already paid unit
\[
              T(T-30)(T-37)(T^2+7T+38)\bar D(2T),
\]
using the [shared local ingress](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-common-affine-scope-and-quadratic-target/README.md), [quadratic-scale closure](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-scale-support-degree-1681-and-midpoint-target/README.md) and [filled exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-all-place-filled-unit/README.md). The full \(F\) leader is **not** read in this test; the proposed support can be larger than the actual shared paid support. The saturation exponent is at least the input scale degree, and exact quotient, multiply-back and remaining coprimality are checked. No conclusion is drawn at an unguarded scale or a projective pole of \(r\).

Factor only the resulting degree-\(\le44\) polynomial, check irreducibility, squarefree factors, exact multiply-back and disjointness. For each irreducible factor, specialize the original three equations once in its finite field, and take their actual common \(r\)-gcd, removing repeated roots by monic division. All conjugate scale roots follow by exact coefficient Frobenius; geometric \(r\)-counts do not presume splitting over the selected scale field. A specialization where **every** original equation is zero is printed as OPEN-vertical and never interpreted as empty. Other surviving factors include the exact residue gcd coefficients for a subsequent independently justified filter. In particular it would take a new proof or check to couple any such survivors to the characteristic-zero physical equations.

## 3. Hard limits and intended read

One receipt and its exact provenance; at most one \(3\times3\) coefficient determinant and three Sylvester determinants of size at most four, one degree-\(\le44\) scale factorization, and at most 44 degree-\(\le2\) specialized \(r\)-gcds. No scan over unselected sources, alternative primes or marker lines. The optional path only selects the same hash-verified canonical research directory. Uses the pinned-workflow Python-FLINT degree-one and extension APIs, an internal 10-second cap, hard outer 15 seconds, 1 GiB, file cap 64 KiB, and counted stdout 32 KiB. Any failed guard or incomplete result gives no inference. No observed output is included in this held package.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=1s 15s python -B replay.py
