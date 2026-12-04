# A single exact clean-opening section

At g=1, U=559 in F_1031, with U²−2U−1=0, the symmetric tensor
S has V-degree 18 and leading coefficient 405. The original
curve is 821 times this tensor (leading coefficient 523).
The clean archive polynomial incidence obtained by omitting
zero-based row 3 and using **primitive** cofactors has V-degree
252 and leading coefficient 585. The recorded exact Bézout
multipliers of degrees 251 and 17 give S*A+I3*B=1. This needs
only 270 coefficient checks.

The generator compares the full specialization coefficientwise:
the actual signed deleted-column vector from literal marked
words agrees with the original divided-power construction,
all six clock pairs use the same order and reflection, and each
clean archive row is twice the corresponding original row.
The four determinants therefore differ by precisely 8. The
original curve divided by the paid guard agrees with the
checked integer tensor times 2^46·7^4. The files pin the 22
input blobs from eba7e9127ad793ecb6f0842c272eb0b158bf40ba.
No FLINT, Lean build, or dense bivariate projection is used.

    sha256sum -c SHA256SUMS
    python3 -B check_section.py
    python3 -B section.py --repo "$MAIN"

## Global degree-cap derivation (mathematical, not a Lean receipt)

Consider V as the polynomial variable, with g indeterminate in
the coefficient domain O[g] and U the quadratic generator in
O=Z[U]/(U²−2U−1). The tensor's checked total triangle degree 18
gives degree at most 18 in V because U+V and UV are affine in V.

For the incidence, each literal calibration cell is at most
cubic in V: the signed word tail is a linear factor times one
affine-V mark plus a cubic factor times fixed hops. Its shifts
by evaluated unit corners and reflection preserve that cap.
Each bilinear calibration row is quadratic in cells, and each
raw signed cofactor is cubic in those entries, so the latter
has V-degree at most 18. The paid common factor
g^4 D(U)D(V), D(x)=x³(x−1)²(x−2), is nonzero of V-degree 6 in
this domain: D(U)=2U²≠0 and g is indeterminate. The primitive
cofactors therefore have degree at most 12 (the zero case is
immediate). No quotient by a specialized, possibly zero
denominator in the residue field is required.

In the shifted calibration tables, the unmarked entry is
degree ≤3 and each singly marked entry degree ≤15. Each
middle-clock pair is their cross product and has degree ≤18.
The six ordered pairs have maximum coordinate degrees
(0,0,12,18,18,12). In each of the first three incidence rows
the two nodal readings are degree ≤63: each word is
multilinear in its pair coordinates, and the signed tail
adds at most 3 to the sum of their degrees. For a row clock
pair of degree d, its homogeneous rear brackets have bounds
68+d and 68+3d; the forward cubic pays at most 3d and the
linear clock factors at most d. Consequently the row's
three entries have degree ≤68+4d. The three rows used in I3
have bounds 68,68,116, giving the global V-degree bound 252.
No fifth ratio or row 3 is present in this determinant.

This packet certifies one finite section and gives the
algebraic degree argument needed for a later fixed-degree
Sylvester nonvanishing proof. The global degree argument,
the physical HasOrder linkage, and algebraicity have not
been compiled here. There is no integrality, valuation or
stage-count conclusion.
