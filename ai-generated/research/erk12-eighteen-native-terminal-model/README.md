# Actual ERK12 grade-six unit-clock marker

Let the original explicit tableau be strict and satisfy the reviewed
ordinary `HasOrder 12`. Let T be an actual numerical grade-six column,
meaning T ∈ E₆ = `treeSpace A 6`, and suppose its nonzero physical
coordinates occur only at clock one. No assumption is needed on how
many such rows occur, on signs, on other clocks, or on where in the
chronological order the support occurs.

Write P(X)=X D(X), with
D(X)=132X⁵−330X⁴+300X³−120X²+20X−1. The actual audited theorem is

    T − (42 · bT) P(c) ∈ F₆,

where bT is the actual ordinary row-column pairing and
F₆ = `zeroSpace A 6`. The unit-clock support makes every ordinary
probe of T equal bT. The first physical clock is zero by strictness,
so both T and P(c) are zero at the original origin. The six exact
probes of P(c) are 1/42. Thus the origin-paid grade-six Cauchy
criterion on their difference earns the actual zero model. If bT=0,
the same theorem makes T pure, with no normalization division.
If bT≠0, the companion theorem divides by the genuine nonzero
42·bT to give a marker of model P.

At the sharp f₆=7 width-eighteen entrance, the
[actual rank frame](../erk12-eighteen-native-rank-ingress/README.md)
already produces a literal last *active* coordinate t, at clock one
and in E₆. This packet attaches the exact model 42 b(t) P(X) to its
literal stage axis, and the paid grade-five/six mixed product then
gives F₅(t)=0. F₆(t)=0 is supplied only with the separate genuine
one-rank step hypothesis (then F₆=F₅+CF₅). In particular the
f₅=5,f₆=7 spill is not silently made terminal-zero. No identification
of t with physical 18 is used.

This is the true grade-six marker required by the mathematical
[sharp terminal proof](../erk12-eighteen-six-pure-surplus/README.md)
and the [growing/delayed marker branch](../erk12-eighteen-last-minimum-complete/README.md).
It proves the scalar model from an actual column and its support,
not the existence or chronological delay of a nonliteral marker.
It does not claim a new mathematical stage bound or the complete
native width-eighteen exclusion.

## Build and exact replay

`ERK12WidthEighteenTerminalArithmetic` uses only Init. Its six
cleared moment identities and all 42 denominator divisibilities
were kernel-checked on stock Lean 4.34.1, 4.35.0, 4.36.0, and
4.37.0-rc1. The common denominator is 27720 and the scaled
moment is 660 exactly. The pinned field proof uses this portable
data by an explicit natural/integer/carrier cast and constant
denominator cancellation, not a modular guess or a compiler axiom.

After the public native rank and pure ghost packets at bdecfbf9,
build `order.txt` under the same pinned Lean/Mathlib 4.36.0.
No additional project module beyond those packets is required.
The pinned model source compiled warning-free. All five reported
axiom lists contain only `propext`, `Classical.choice`, and
`Quot.sound`. Run `python3 -B replay.py` for a separate
standard-library exact check and `sha256sum -c manifest.sha256`
for the source inventory.
