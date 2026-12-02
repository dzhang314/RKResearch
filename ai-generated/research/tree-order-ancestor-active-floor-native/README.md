# The nonsingular stage floor counts actual output ancestors

At order eight, if a lower triangular ten-stage tableau over a field has nonzero diagonal entries, **every physical stage has a chronological path to an individually nonzero output weight**. A path may be empty. There is no sign, abscissa-distinctness or constant-diagonal assumption. This does not say that every output weight is nonzero, or that one path visits all ten stages.

The general proof has two parts.

1. **Remove stages without changing the elementary weights.** Let $J$ contain each index of nonzero output weight, and assume $A_{ij}=0$ whenever $i$ is retained and $j$ is omitted. Then restricting any stage vector to $J$ commutes with applying $A$. It also commutes with coordinatewise multiplication. Induction on the actual rooted tree therefore identifies its Butcher weight vector at every retained stage with that of the restricted tableau. Since the omitted *individual* output weights vanish, the complete elementary-weight series is identical. The [native restriction theorem](../../lean/RKCert/ReviewedNative/TreeOrderAncestorRestriction.lean) works over any commutative semiring, irrespective of triangularity or order.
2. **Apply the sharp cardinal restriction to the right set.** Let $J$ consist of the ancestors of individual nonzero weights, using edges $j\to i$ with $j<i$ and $A_{ij}\ne0$. Lower triangularity and closure under adding one edge give the first step's two premises. Sorting $J$ in its *original* chronological order preserves triangularity and all retained diagonal entries. Thus the [published nonsingular floor](../../lean/RKCert/ReviewedNative/NonsingularDIRKQuadraticFloor.lean) applies to the restricted tableau and bounds $|J|$, not merely the displayed number of rows: at every positive achieved order $p$, its value is $\lceil\lfloor(p+1)^2/4\rfloor/2\rceil$. This holds over a field if every diagonal entry is nonzero, or over a nontrivial commutative ring if every diagonal entry is a unit. No stronger nonzero-diagonal ring assertion is made. At order eight the floor is ten, which proves the opening statement. In a saturated tableau each sink has nonzero individual weight: its only possible path to a weighted stage has length zero. [Native stage-floor and sink results](../../lean/RKCert/ReviewedNative/NonsingularActiveStageFloor.lean).

As a check on the support hypothesis, equal abscissae with cancelling weights do **not** license the same deletion. Take rows $(1,0,0)$, $(1,1,0)$, $(1,-1,1)$ and weights $(1,0,-1)$. The first and third abscissae are both 1; nevertheless $b^T A c=1$. [The independent integer control](direct.py) also recomputes all retained stage vectors and outputs through order nine for 55 signed triangular tableaux, including skipped edges, noncontiguous ancestor sets and zero-weight ancestors. The universal result is proved by Lean on every tree, not by these sample data.

## Replay

The [fresh importer](Consumer.lean) states the real strict special case with the genuine graph relation and prints the axioms of the general field, ring and all-tree results. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. This packet addresses the active-graph premise of the strict SDIRK8 depth classification; it does not constitute a complete native proof that the real stage minimum is eleven.

From this directory in the canonical checkout, using the pinned Lean 4.36.0 executable and Mathlib/package library path:

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -Bu direct.py | cmp - direct-exact.txt
python3 -Bu replay.py plan | cmp - closure.txt
python3 -Bu replay.py run --lean "$FULL_LEAN_4_36" --mathlib-path "$MATHLIB_PATH" --build "$d/active-floor" > "$d/active-floor.log"
cmp "$d/active-floor.log" native-exact.txt
```

The 16-source replay starts empty, admits no precompiled project modules, uses one compiler worker and stops on the first warning, error or per-file 30-second timeout. No checkpoint from any SDIRK9 witness or SDIRK8 numerical elimination is required.
