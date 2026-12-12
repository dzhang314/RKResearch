# The optional discriminant factor is unnecessary in the one-nonfixed-root proof

**Append-only audit.** In the [historic one-additional-nonfixed-root certificate](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit/README.md), the variable names \(e,j\) in the replay denote homogeneous numerators over a common denominator \(L\), not the actual harmonic sum and product. Its optional guard factor \(e^2-4j\) should therefore not be used as the actual harmonic discriminant: the corresponding homogeneous discriminant is \(e^2-4jL\). This audit deletes that guard factor altogether, without replacing it by a stronger assumption. It does not change the historic bytes.

The [original symbolic row identities, true divisions and primitive parameterization](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit/README.md#3-parameter-recovery-including-the-degree-drop) are unchanged. The revised saturation uses only the actual nonzero parameter denominator \(L\), harmonic product \(j/L\), \(Q(2)\), \(U\), the true leading cubic coefficient, and in the regular calculation the earned Cramer denominator. Computing in the exact midpoint and quartic coefficient fields **without any discriminant saturation** still yields the required degree bounds, unit leaders and constant gcds at all five split places. The exact leading-degree-drop calculation is unchanged and still passes. The historical transcript is reproduced byte for byte.

This independently restores the exact scope of the historic exclusion and its use in the [one-shared-root join](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-shared-complete/README.md); no candidate roots or ordinary stage bounds change. The direct two-nonorigin-shared descendants cite the historic work for its original row identities, not for this guard saturation.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
