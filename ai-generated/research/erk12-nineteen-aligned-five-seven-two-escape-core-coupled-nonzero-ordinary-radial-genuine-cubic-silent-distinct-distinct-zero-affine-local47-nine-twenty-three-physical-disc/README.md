# Excluding the \((9,23)\) residue physically, without affine tenth recovery

**Theorem.** In the previously paid zero-affine regular real nineteen-stage \(F\) chart, no actual point can have \(t\equiv9,\ r\equiv23\) at the same place over 47. This is a check of the original tenth, eleventh and twelfth equations, not a common-zero claim for the cleared first-eight rank matrix. It uses no division by the affine first-square coefficient at the residue. It neither addresses other \(47\)-adic residue pairs nor changes the unrestricted real ERK12 interval **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the [original tenth quadratic](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md#3-one-exact-remaining-curve-and-a-nonzero-later-norm) and the [symmetric physical moment coordinates and later projections](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md). The remainder on each old quadratic is simply the invertible Vandermonde change to its two coefficient rows. The replay computes the old head/tap coefficients at this residue with their original inversions. It uses the true implicit quadratic for the tenth, not the ratio of the first divided square coefficients.

## 1. Only one of the two tenth branches survives its own square

The evaluated \(r\)-leader of \(F\) is a unit, equal to 18 in residue. The original \(B_{10}\) is unit-led with reduction
\[
                    16(X-23)(X-9).
\]
It agrees up to a unit scalar with the original lower augmented determinant after the known old-factor division. Thus the true tenth coordinate is integral and reduces to either 23 or 9, even at a place with further ramification or residue extension.

At each root use the first three original calibrated lower rows to solve for the head and its two old-donor moments. Their residue determinants are respectively 26 and 46, so the actual solution is integral and must reduce to the respective witness. All four original linear rows agree. At 23 the head and moments are \(8,20,20\), and the unscaled original tenth square has residue 31. This excludes that root using only a unit-solved original system. At 9 the head and moments are \(32,39,2\), and the tenth square has residue zero.

## 2. The remaining tenth root cannot advance through the physical twelfth

At tenth residue 9 the original eleventh Cramer square, after the known old factors are divided out, has a unit leader 22 and monic quartic
\[
                   U(Y)=Y^4+28Y^3+25Y^2+7Y+40 .
\]
The true eleventh coordinate is therefore integral. Work over the finite residue algebra \(\mathbb F_{47}[Y]/(U)\), not just one chosen eleventh residue. The original eleventh head pivot and four-row solve both have norm 23, each used five-row solve has norm 17, and each original nine-row grade-seven calibration has norm 41. Thus these matrices or scalars are units throughout this algebra. At every possible eleventh residue they recover the actual head, moments and calibration integrally. No poles are resolved merely by formally choosing a quotient representative.

The original twelfth quadratic after its actual old-factor division has unit leader, with multiplication norm 20 over the same algebra. Thus the true twelfth coordinate is integral and has to satisfy that quadratic and all three original divided-square remainders. The multiplication norms of their quadratic resultants are \(9,3,17\) modulo 47. In particular none can vanish at any root of the eleventh quartic: an evaluation at that root is a nonzero algebra homomorphism, and a unit cannot map to zero. This excludes every eleventh/twelfth extension residue compatible with tenth residue 9. Both tenth residue branches are now impossible.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
