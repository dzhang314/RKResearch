# The native visible-top budget-five fourth-tap gate, at any weight shift

Consider an actual strict explicit tableau over a characteristic-zero
field with weighted rooted `HasBetaOrder m p`. For a genuine
grade-\(g\) numerical vector zero before a literal six-slot suffix,
pay \(g+6\le p\). If its true fifth tap \(bA^5v\) is nonzero,
then its true fourth tap \(bA^4v\) is zero.
This is the visible-top branch; the physically separate
[zero-top argument](../erk12-weighted-eleven-native-no-top/README.md)
does not follow by division or continuity.

The weighted two-clock and commutator words are exact on the genuine
stage bank. With an original \(q\)-tap the two factors are
\(m+q+1\) and \(m+q+2\), and the commutator cancellation is
\((m+q+2)-(m+q+1)-1=0\). All resulting clock and pure reads are
paid at their actual advanced grade. The adjacent equal-clock
response comes from the literal vanishing of the corresponding
physical coordinate of \((Y-y_j)A^jv\).
No common stage order, generic distinct-clock assumption, or
uniform nonzero preceding tap is imposed.

The \(R=3\) certificate binds its three readings to the original
physical causality after the genuine nonzero top pivot.
The intermediate reciprocal vanishes by the two adjacent cuts.
At budget four, the next-degree proportionality joins the distinct-
and equal-clock alternatives on the **whole** late rooted space,
including zero top vectors. Apply the common ratio to the actual
\(Av\) and \((Y-y_0)v\) to obtain the fourth-tap zero.
The exact field-level \(R=3\) and wedge algebra is reused from the
public ordinary packet, but no ordinary order premise is used
for any logical dependency of the weighted results.

This module does not classify detector clocks or eliminate a whole
weighted-width equality. To get the full literal Fin16 fourth-tap
gate, join this with NoTop and the earned last-weight guard from the
[weighted equality frame](../erk12-weighted-eleven-native-equality-frame/README.md).

## Replay

The topological source order and direct public imports are:

1. `ERK12BetaPaidClockWords`: `ERK12BetaWeightedWords`,
   `RKCert.ReviewedNative.ERK11BudgetFivePhysicalClock`.
2. `ERK12BetaPaidR3Cut`: previous file and
   `RKCert.ReviewedNative.ERK11BudgetFiveNativeCut`.
3. `ERK12BetaBudgetFiveVisible`: previous file and
   `RKCert.ReviewedNative.ERK11BudgetFiveNativeVisible`.

With the directory of the compiled predecessor outputs and the
repository-pinned OLean roots on LEAN_PATH, from here run:

    for module in ERK12BetaPaidClockWords ERK12BetaPaidR3Cut ERK12BetaBudgetFiveVisible; do
        lean -j1 -M2200 -o "$module.olean" "$module.lean" || exit
    done

Verified without diagnostics in 18.5, 15.2 and 2.9 seconds respectively,
on Lean 4.36.0 compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All nine printed endpoints use only `propext`, `Classical.choice`
and `Quot.sound`. These are pinned Mathlib sources, not
standalone Init certificates. There are no new compiler leaves.
