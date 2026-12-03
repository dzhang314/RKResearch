# Native exclusion of the degree-seven undetected donor phase

Let \(A,b\) have ordinary rooted-tree order eight over a characteristic-zero field. Suppose \(A\) is lower triangular on at most ten stages and every diagonal entry is the same nonzero \(g\). If there is no eight-edge strict dependency path ending at an individually nonzero output weight, then \(g\) belongs to the original degree-28 phase: there exists \(z\) satisfying \(\mathrm{Point}(\mathtt{twentyEight},g,z)\). In particular, the degree-28 diagonal polynomial vanishes at \(g\). This is `short_has_twenty_eight_point` in `SDIRK8BlindSevenPhysical.lean`.

The new field theorem `BlindFile7.closes` excludes the entire alternative degree-seven phase in the no-eight-path branch when the original weighted ordinary defect is zero. It holds for every original \(\mathrm{Point}(\mathtt{seven},g,z)\), not just one real embedding or one root of the clock quadratic. The separate detected-case theorem supplies the weighted-zero hypothesis for the physical corollary. This packet neither excludes the degree-28 phase nor constrains tableaux that already have the required eight-edge path.

## How the original scalar calculation enters the proof

1. The physical adapter supplies the two original equations at the distinct donor rows, read at \(t\) and \(2-t\). In this phase `BlindReads7` proves that the concrete data are the original \(W_0,\ldots,W_4\), the model values \(V_0,\ldots,V_4\), both signed charges, and the two original order-paid square moments. The \(V_4\) model is a reference, not an extra order hypothesis. Five groups of normalized shifted-word formulas and two groups of genuine product-tree traces are proved directly from their definitions before specialization.
2. `BlindFile7.valid` verifies the live fixed charges, distinct fixed clocks, scale and denominator equations, and the origin equation identically in \(t\). The origin equation has degree at most two. The unreduced donor residual has degree at most six: its corrected-square term has degree at most four and its signed-mass term at most two; the ordinary donor mass is affine and the donor mark quartic. `PolynomialFunctionGrid.grid` proves the requisite finite evaluation principle in the coefficient field. Thus three or seven exact comparisons prove identities of functions, not empirical tests. There is no denominator in \(t\), in \(2-t\), in their difference, or in a donor/fixed separation.
3. The two unsaturated sextics and their two degree-five Bézout cofactors come from the pinned original witness. Twelve packed coefficient identities prove \(A(T)L(T)+B(T)R(T)=1\) in the full original quadratic clock algebra. Here \(A\) is the actual raw residual, and \(B(T)=A(2-T)\); both equalities are proved on the entire field, including collisions. The two physical equations therefore contradict the identity. Neither an individual weight nor a donor tap was assumed invertible.

## Reproduction

From the repository root, write `$P` for this packet path:

~~~sh
python3 -Bu "$P/generate.py" --repo "$PWD" --degree 7 \
  --emit "$(mktemp -d)" --compare ai-generated/lean/RKCert/ReviewedNative
python3 -Bu "$P/direct.py" --repo "$PWD" --degree 7
python3 "$P/replay.py" run --repo "$PWD" --lean "$LEAN_436" \
  --mathlib-path "$MATHLIB_PATH" --build "$(mktemp -d)"
~~~

The source generator uses SymPy 1.14.0 and python-flint 0.9.0. It regenerates all 83 arithmetic/model source files (751,230 bytes). The independent direct check first replays the original field-integral witness, then reads the actual Lean bank and compares it at 13 donor coordinates including all three fixed-label collisions, as well as checking the coefficient identity. `first-check.tsv` gives individual timing and source/receipt hashes. The fresh nine-theorem consumer was checked on Lean 4.36.0. Its dependencies are only `propext`, `Classical.choice`, and `Quot.sound` when needed. No new warning is accepted; the cold replay retains the separately pinned inherited `GradedProducts` linter message.
