# Literal 13-stage exact-order-11 DIRK over F331

**Result.** The attached coefficient array is a literal lower-triangular Runge–Kutta tableau over \(\mathbb F_{331}\), of **exact order 11**. The diagonal includes zero and unequal nonzero values, so this is ordinary DIRK, not ERK or SDIRK. The order-12 star with eleven leaves has factorial-scaled defect \(125\ne0\) in this field. This is an existence statement over the stated finite field. It does **not** infer an exact characteristic-zero method or a real place by reduction.

## Construction scope

This is a positive scout in the normalized weighted-first **K3** shape of the [remaining two-ghost D360 field](../dirk11-thirteen-weighted-first-two-ghost-degree360/README.md). Its exact old clock source has a split residue place \(331,z+122\), i.e. \(z=209\). The recovered residue geometry is \(a=53,\ p=289,\ r=322,\ s=134,\ \tau=319\); the old proper reverse numerical order of the witness is \(33,286,327\). The earlier-forward Radau numbers relative to \(c_a\) are \(y=109\), then \(x=157\). Choose dirty clock ratio \(\eta=\xi/c_a=1\). This makes the *physical* dirty row share \(a\)'s numerical forward clock; distinct physical roles are retained. See **split-place.txt** and the actual complete **tableau.json**.

The builder recovers the signed ordinary cardinal weights from quadrature, the five ghost \(G\)-weights from moments, and the old raw scale from the literal first old row. The paid weighted first through fourth powers reconstruct the four active ordinary source columns; the actual forward Radau row fixes its own column. The reverse \(V,NV,N(XV),N(X^2V)\) fit reduces remaining ghost taps to small triangular Vandermonde rows after the known early x/y taps. The program chooses \(NW(1)=W(X)\) for the terminal column and uses the literal origin column sums. Whatever the derivation, existence here rests on the array itself passing the complete rooted conditions.

## Independent checks

With SymPy and python-flint available for the builder:

    python3 build.py --output /tmp/k3-tableau331.json
    python3 replay.py

The builder uses a binary graft catalogue for unordered rooted trees; the independent **replay.py** is integer modular arithmetic only and enumerates multisets of children by increasing indices. The counts by order \(1,\ldots,11\) are \(1,1,2,4,9,20,48,115,286,719,1842\), totalling 3,047. The independent replay checks exact consistency of the given \(c\) with the row sums, literal triangularity and unequal diagonal entries, each of those 3,047 conditions, and the unit next-order star defect. **construction-receipt.txt** and **literal-receipt.txt** are the two receipts.

The [native Lean proof](NATIVE.md) also checks the actual rooted order
conditions end to end, and gives the same upper bound over every
nonzero commutative ring of characteristic 331.
