# Rank-two exact cubic and terminal primitive read

For the original fixed roots, let `U = X² D'` with monic
`D`. The anchored quintic interpolating `U (X−1)(12X−7)`
has primitive ratio
`(175/528)(X−1) − 3(X−1)(X−7/12)²` on those roots.
The genuine terminal model uses integer-scaled `132D);
the primitive ratio of `X · 132D` against this same monic
weight `U` is `(22/7)(X−1)`. The other terminal alias
`(X−1) X · 132D` is zero at all five fixed roots.

Consequently any output head of degree at most three with
these fitted ratios agrees literally with the indicated cubic
plus an adjustable multiple of `X−1`. A forced root at
`7/12` sets that affine multiple to zero. No third distinct
root can occur. These are characteristic-zero scalar facts:
no real isolations, native compiler assertion, or order on a
reduced tableau is used.

Compile `ERK12NativeRankTwoCubicExit.lean` after
`ERK12NativeRankTwoProfileReads` and public
`ERK12NativeCoprimeAnchoredNumerator`. Direct pinned
Lean 4.36 reports only propext, choice and Quot.sound.
