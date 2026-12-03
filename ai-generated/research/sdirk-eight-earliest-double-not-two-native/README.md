# The first doubled height is not two

Take an ordinary order-eight tableau over a characteristic-zero field. Assume at most ten physical stages, a lower-triangular matrix, and a common nonzero diagonal γ. If no eight-edge path of nonzero strict taps ends at a nonzero original output weight, the earlier [two-doubleton theorem](../sdirk-eight-two-genuine-clock-doubletons-native/) gives exactly two doubletons of distinct clocks among the six interior heights. **The earlier doubleton cannot be at height two.** Of the 15 unordered pairs, this excludes (2,3), (2,4), (2,5), and (2,6). The pair (1,2) is not excluded. This is a native necessity theorem, not a new stage bound.

## Why the second clock is fixed

Write N = A − γI and h = c − γ1 = N1. The true forward height is the length of a longest incoming path; active rows are the ancestors of individually nonzero original output weights. Any nonzero strict predecessor of an active row is itself active. The [physical cubic identity](../sdirk-eight-cubic-physical-identities-native/) translates, with no division, to 2N(h²) = N²h + h ⊙ Nh.

Suppose the active source and first height are singletons z and j. The first-height row has a nonzero strict tap from z, and no other strict predecessor, so hⱼ ≠ 0. For each genuine height-two row i, a longest two-edge path into i arrives from j, hence Nᵢⱼ ≠ 0. Earlier-height skipping taps (to the source) are still present, but h vanishes at height zero; Nh is supported at heights at least two, so N²h vanishes at i. Reading the actual cubic gives

    2 Nᵢⱼ hⱼ² = hᵢ Nᵢⱼ hⱼ.

Cancelling precisely the two proved nonzero factors gives hᵢ = 2hⱼ. This conclusion, formalized as `CubicReads.second_clock_twice`, applies at **any** maximum active depth with the two singleton hypotheses; the seven-edge specialization is used only to count actual doubled sites. If the first doubleton were at height two then both of its true clocks would coincide, contrary to the native split-clock result. An individual output weight need not be nonzero to be active, and there is no assumption that every active row lies on one shared longest path.

## Independent checks

`direct.py` enumerates 15,680 second-height row reads in six-stage literal matrices, allows skipped source taps and unrelated inactive rows, and includes non-height-two counterexamples to the numerical conclusion. It independently lists the forbidden pairs and 11 remaining pairs. The general proofs are in Lean; this finite enumeration is a control.

In the canonical packet directory with a project-free, pinned Lean 4.36.0 Mathlib path:

    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c SHA256SUMS
    python3 -B direct.py | diff -u direct-exact.txt -
    python3 -B replay.py plan | diff -u closure.txt -
    python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
