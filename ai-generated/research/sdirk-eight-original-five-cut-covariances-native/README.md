# Five actual clock equations at depth seven, directly from ordinary order eight

For a characteristic-zero field, let the original tableau have ordinary
order at least eight and at most ten stages. Choose $g$ and put
$N=A-gI$. If there is **no eight-edge walk in this literal matrix ending
at an individually nonzero output**, then $L(g)\ne0$ and there exist four
actual physical stage clocks at strictly ordered heights
$0<a<k<l<d<7$ satisfying the five equations below. For a lower triangular
tableau with common diagonal $g$, these are chronological strict edges.
No assumption on the signs, distinctness of clock values, or full
individual output support is made. This is a necessary condition, not an
exclusion of this stratum and not a new stage bound.

## The five equations

Let $E,T$ be lists of marked genuine heights, with their own physical
clocks. Construct a seven-operator reading from $b^TN^7\mathbf1$ by
replacing each selected earlier slot $e$ by $C-c_e I$, and each selected
later slot $t-1$ by $C-c_t I$, where $C=\operatorname{diag}(A\mathbf1)$.
Slots are numbered from zero in input-to-output order. Let $W(E,T)$
denote this reading multiplied by $8!$. Write
$F(E,T)=W(\varnothing,\varnothing)W(E,T)-
W(E,\varnothing)W(\varnothing,T)$. The following five values vanish:

* $F(\{a\},\{l\})$, $F(\{a\},\{d\})$, $F(\{k\},\{d\})$;
* $F(\{a\},\{l,d\})$, $F(\{a,k\},\{d\})$.

The theorem identifies these values with actual evaluated **scalar word
polynomials**, not just zero matrix determinants. In particular, the
first three are bilinear in their two marked clocks and the latter two
trilinear in theirs. Identifying candidate factors or exhausting the
resulting equations is not part of this packet.

## Why they hold

The [original tall-root result](../sdirk-eight-tall-root-depth-eight-full-native/README.md)
ensures a true seven-edge walk and rules out its exceptional $L=0$
diagonal at this height. At least four of the six interior occupied
levels are singletons. At one such level, a filtered incoming column
and outgoing row can meet in only one actual coordinate. All $2\times2$
minors for any two eligible incoming and outgoing words vanish.
\(C-cI\) filters the incoming column at its own height; the outgoing
row at the same height acts one slot earlier. This is why later slot
positions differ by one. The schedule-splitting proof includes these
bounds and the individual clock values; it never divides by a
complete or partial reading. The genuine ordered-tree grade budget is
seven slots plus the leaf, so each scalar usage follows from the original
`RKResearch.HasOrder 8`.

The reusable theorem `Graded.ShiftedWords.scheduled_covariance_zero`
works at arbitrary height $H$ whenever $H+1\le p$ and the listed marks
are compatible with their actual sides of a singleton cut.
`Graded.ShiftedWords.exists_five_cut_rows` chooses all four genuine
stage labels existentially for width ten, including in the presence
of zero output weights at some of those stages.

## Reproduce

The new source files under `../../lean/RKCert/ReviewedNative` are
`GradedPathHeightDecorations`, `GradedSingletonWordCovariance`,
`GradedCutSchedules`, `GradedScheduledCovariance`, and
`SDIRK8FiveCutRows`. The closure, including the complete preceding
physical scalar bank, is pinned in `closure.txt`. The source and separate
fresh consumer were checked on stock Lean 4.36.0 with its pinned Mathlib.
The isolated native runner below takes only the Mathlib dependency
search path, no prebuilt project modules. Its per-module limit is 30s.

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The independent control enumerates actual path products for all fifteen
height quartets, includes negative taps, individual zero weights, and
coincident actual row-sum clocks, and checks all five minors. These
test matrices are controls for the cut calculation; none is asserted
to satisfy ordinary order eight.
