# A kernel-checked rooted-tree closure certificate for the 15-stage F13 tableau

The input is the [literal from the twelve-prime packet](../erk10-fifteen-small-prime-split/tableaux-13.json). It is a different literal from an older unarchived F13 fingerprint. [ERK13CoverCore.lean](ERK13CoverCore.lean) and the generated, sharded finite receipts prove a **universal** order-through-ten statement in stock Lean, not a test on a few sample trees. The checker uses only stock Lean `Init` and the Python standard library generator. The generator is untrusted: the kernel checks all numerical and closure claims with `decide +kernel`, not `native_decide`.

* A term `graft s t` adds the right-hand tree as a child at the left-hand root. Every finite rooted tree occurs, by attaching its children one at a time to a leaf. There is no ordered-sibling assumption: allowing all orders only strengthens the universal statement. The normalized finite-field stage vector obeys `V_leaf=1` and `V_(s ◂ t)=V_s ⊙ (|t| A V_t)`; both the Hadamard product and the edge action are reduced modulo 13. Thus `weighted t = |t| b·V_t mod 13` is exactly the normalized rooted order condition, equal to the tree factorial times the usual elementary weight. This is the same normalization as the [repository's vector-cover bridge](../../lean/RKCert/ReviewedNative/ERKNormalizedVectorCover.lean).
* At grades one to ten the cache has `1,1,2,4,8,16,35,74,163,356` distinct profile classes within each grade (660 total). It provides 304 edge actions for grades below ten and all 1,414 valid grafts. The core proves by induction that closure, grading, action and payout receipts cover **every** term through grade ten. No assumption that Python has counted or classified every ordinary rooted tree is needed.
* The matrix is strictly lower triangular by definition and a uniform stock theorem. The explicit ten-leaf bush has size 11 and normalized value **4**, instead of 1, so its discrepancy is 3, a unit mod 13. In particular the result is exact order ten, not just order at least ten.
* The exported theorem is `ERK13Cover.exact_all`. It is an independent stock-Lean modular-arithmetic formulation. It does not pretend to import the Mathlib-dependent `RKResearch.HasOrder` declaration, nor to formalize the characteristic-zero or p-adic consequences of the separate work.

## Rebuild

```sh
# From this packet; the target is a disposable empty directory.
LEAN=/absolute/path/to/lean JOBS=2 ./build.sh /tmp/erk13-cover-test
```

[generate.py](generate.py) produces deterministic Lean source shards and the inventory `modules.txt`, not trusted proof objects; [build.sh](build.sh) then compiles 74 modules and prints the theorem's axiom dependencies. No precompiled objects are shipped. The full proof includes the finite universal induction; the [exact Python and independent leaf-graft enumerators](../erk10-fifteen-small-prime-split/README.md) remain useful independent checks of the 1,205 ordinary conditions.

All four supported releases passed: [4.34.1](exact-stock-4.34.1.log), [4.35.0](exact-stock-4.35.0.log), [4.36.0](exact-stock-4.36.0.log), [4.37.0-rc1](exact-stock-4.37.0-rc1.log). For each release the 69 non-aggregation modules had already compiled from sources verified byte-identical to the final generator, then all five final/aggregation modules were rebuilt with explicit glue parameters. The printed proof dependencies on the first three are `propext, Quot.sound`; the fourth also reports `Classical.choice`. None report `sorryAx` or native-evaluation axioms.

The [compressed source distribution](checked-sources.tar.gz) is the identical batch of 74 human-readable Lean sources plus `modules.txt`. It contains no binaries and is optional: the generator recreates the same sources from the literal.
