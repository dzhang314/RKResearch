# Quiet-pool and scale-two necessities for the separate marked cut-12 chart

The three checked sources have independent scopes. QuietFiveTailScalar
takes exactly seven normalized equalities and proves the nonzero
r tap, equality with the quiet block clock, and the separate scale-two
edges. It assumes no higher transpose read and does not itself pay
those seven equations on the original chart.

LobattoScaleTwo checks the literal integer Bézout identity on D(X)
and D(2X), with constant 917, D(2)=903, and the reflection identity.
The resulting guard applies to a nonzero fresh Lobatto root and
any actual off-unit donor's reflected clock in {1} union Z(D).
No root approximation, ordering, or floating-point information is used.

StepTwoOutsideQuiet is actual original Fin18 HasOrder 12. In the
literal-axis entirely-raw exact-eight minimum chart, if an actual
primitive step-two row is outside L, then one of any two distinct
allowed pools has zero total mass for every step-three row.
This includes the possible invisible step-two direction: the
relative-rank bound makes L plus its span equal L+P3, without
claiming the latter is a priori clock invariant. A nonzero
block mark takes the independently checked invariant hyperplane.

These modules do not by themselves exclude the marked cut-12
chart. DERIVATION.md records the independent original ingress
and exact whole-block scope that remain separate. A reused earlier
allowed class is never replaced by a cropped later pool.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Check SHA256SUMS, optionally run both exact SymPy scripts, and then
compile the three module stems in ORDER.txt in a fresh output
directory with the exact cached public objects and Mathlib on
LEAN_PATH. The two project source pins are in PUBLIC_DEPS.tsv.

    sha256sum -c SHA256SUMS
    python3 check-quiet-polys.py
    python3 check-scale-two.py
    out=$(mktemp -d)
    while IFS= read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt

The three builds were 2.016, 1.923 and 1.853 seconds. All printed
theorem endpoints use only standard axioms, with the three
integer identities requiring only [propext, Quot.sound].
