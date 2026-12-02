# Original order eight forces eight strict edges at a seventh tall root

**Native theorem.** Let $K$ be any characteristic-zero field and $(A,b)$
an ordinary order-eight tableau with at most ten rows. Assume $A$ is
lower triangular with common diagonal $g$, and put

$$L(g)=1-56g+1176g^2-11760g^3+58800g^4-141120g^5+141120g^6-40320g^7.$$

If $L(g)=0$, there exist nine strictly increasing physical row indices
$i_0<\cdots<i_8$ with $A_{i_{j+1},i_j}\ne0$ for $0\le j<8$ and
$b_{i_8}\ne0$. Equivalently, the true seven-edge sum cannot vanish at
active depth exactly seven. Without the hypothesis on $L$, the packet
also supplies a shorter native proof of the previously known
**seven**-edge conclusion. Neither endpoint assumes that all original
output weights are nonzero, that clocks are distinct, or that path
weights have the same sign. The eight-edge conclusion here applies to
the tall-root diagonal case only. No new minimum stage count is claimed.

The main theorem is
`RKResearch.Certified.Graded.ShiftedWords.HasOrder.eight_strict_edges_at_tall_root`;
the unconditional corollary ends in `HasOrder.seven_strict_edges_always`.
Their premises are the original `RKResearch.HasOrder 8` and the ordinary
matrix/diagonal hypotheses above, not an externally supplied list of
scalar equations. The original source-level argument is
[here](../sdirk-eight-tall-root-active-depth-at-least-eight/README.md).

## Why the graph premises hold

1. Act on a genuine normalized tree by $N=A-gI$ or by $C-zI$, where
   $C=\operatorname{diag}(A\mathbf1)$. On a tree of order $n$, adjoining a
   unary root multiplies its normalized column by $n$ times $A$; adjoining
   a leaf at the root gives the clock product with no such factor. The
   original order equations give a final normalized read of $1/n$.
   Induction on the word therefore determines the physical output of
   **every** list of these operations whose length plus the input tree's
   order is at most the paid grade. This small adapter has no dependency
   on any other SDIRK elimination.
2. Expanding the resulting grade-seven formulas pays two tall identities,
   seven one-mark identities and ten two-mark identities. The one-mark
   slope is nonzero at $L=0$: the two explicit integer Bézout identities
   in `SDIRK8ShiftedScalarDefs` exclude both a zero six-hop sum and a
   zero two-mark coefficient. Thus the [marked graph
   theorem](../sdirk-eight-graded-path-marked-cuts-native/README.md)
   applies. It accounts for every active ancestor of an individually
   nonzero output and allows intervening path products to cancel.
3. A nonzero entry of $N$ for a lower triangular common-diagonal tableau is
   strictly below the diagonal and is the same individual entry of $A$.
   This converts the walk into the stated original chronological path.

Independent exact rational sign brackets for the seven real roots of
$L$ appear in `direct-exact.txt`; the degree and seven sign changes
exhaust its real roots. The root isolation is not needed by the native
implication, which holds for any $g$ satisfying the displayed equation.

## Reproduce

The eleven new proof sources are in `../../lean/RKCert/ReviewedNative`.
`SOURCE-SHA256SUMS` pins these plus this packet's exact inputs;
`closure.txt` pins the complete transitive source DAG, including the
fresh consumer. Lean 4.36.0 and its corresponding Mathlib release were
checked. The replay uses no prebuilt RK modules. It creates a fresh
output directory, rejects warnings, runs one process and caps every
individual source at 30 seconds.

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The new source checks and fresh axiom report appear in `first-check.tsv`
and `native-exact.txt`. All six audited endpoints use only the standard
axioms. `direct.py` builds actual rooted trees and uses their exact
factorials, independently of the Lean scalar recurrence. It checks each
identity at eight distinct diagonals: all readings in question have
degree at most seven, and the one-mark identity is affine in its shift
(two distinct shifts checked). Its 13 diagonal tests per Bézout identity
similarly suffice for degree at most twelve. This exact replay is a
separate check rather than a premise of either native theorem.
