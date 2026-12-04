# A strict codimension bound for native DIRK stage spaces

The new [native theorem](../../lean/RKCert/ReviewedNative/MarkedStrictCodimension.lean) formalizes the [marked-discrepancy bound](../dirk-marked-krylov-strict-codimension/README.md) on the original reviewed `HasOrder` predicate. It applies to lower-triangular tableaux over a field, not just over the real numbers. The relevant degree and stage counts are explicit:

* `treeSpace A j` spans Butcher weight vectors of trees **with at most j+1 vertices**.
* `zeroSpace A g` is spanned by differences of normalized weight vectors of two trees having the same size at most g+1. Its elements have zero exact scalar stage polynomial; they need not all come from a single homogeneous degree.
* Set `ell = diag b f`. Its sites are the distinct abscissae at which at least one **individual** coefficient `b i * f i` is nonzero. A pooled sum at such a site may be zero.

For any `f ∈ zeroSpace A g` with `4 ≤ g`, let `j,k` satisfy `g+j+k+1 ≤ p`. If the marked row has at least `k+2` sites, then the annihilator of `treeSpace A j` has dimension at least `k+2`. The proof uses the ordinary order conditions on products of weight vectors, polynomial interpolation on the marked sites, and the two reflected DIRK identities. No reverse-tableau order hypothesis or new axiom is introduced.

In particular, for an order-fourteen tableau, any size-five discrepancy active at four distinct sites forces the span of all weight vectors through size eight to have dimension at most **s−4**. Thus for twenty stages that space has dimension at most sixteen. This is a conditional rank restriction; it neither yields an order-fourteen tableau nor proves that twenty stages are impossible.

## Replay and scope

The source and importing consumer passed a warm native Lean 4.36.0 check. The audit prints only `propext`, `Classical.choice`, and `Quot.sound` for each endpoint. Other Lean stocks were not run in this check. For an independent cold build from the pinned source closure and a matching Lean/mathlib installation:

~~~
sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > cold.txt
~~~

The last command rebuilds only the listed research dependencies; its two final axiom reports must match `axioms.txt`. The earlier independent [integer and rational tree audit](../dirk-marked-krylov-strict-codimension/README.md) remains available.
