# The ordinary real strict SDIRK9 tableau in thirteen stages

**Goal.** Exhibit one real lower-triangular 13-stage tableau with a common positive diagonal and `RKResearch.HasOrder 9 A b`. This is an upper-bound theorem about the original ordinary stage readings. The already published [nonsingular lower bound](../../lean/RKCert/ReviewedNative/NonsingularDIRKQuadraticFloor.lean) is separate: no stage-count conclusion is assumed to build this witness.

## How the proof reaches the ordinary tableau

1. **Read one simultaneous real solution of the coefficient equations.** The [real-split certificate](../sdirk-nine-thirteen-real-split-native/README.md) gives roots $q,z$ of the fixed degree-eight and cubic polynomials, $\gamma=(7q+2)^{-1}>0$, and two distinct ordered roots $u_i<v_i$ of each of five actual monic quadratics. The ten rational-coefficient comparisons in [ActualPairData](../../lean/RKCert/ReviewedNative/SDIRK9GradedActualPairData.lean) identify *those* quadratic sums and products with the entries of the dense data. Different pairs need not be disjoint, and the proof does not use an irreducibility assertion or a numerical approximation as a root. These roots are shifted coordinates $h$; the physical row-sum abscissae are $\gamma(1+h)$.
2. **Evaluate the actual split-stage algebra.** There are three scalar sites and five two-dimensional sites. For $X^2-sX+p=0$, multiplication of $(a,b)$ by $(c,d)$ gives $(ac-pbd,ad+bc+sbd)$. Evaluation at the two roots and inversion by their nonzero difference identifies the two coordinates with two ordinary stages. The interpolation denominators occur *only within a pair*. The strict part of the original stage matrix lowers the physical block level, and multiplication by the block-diagonal evaluation/interpolation matrices preserves strictness. Therefore the chronologically reindexed ordinary matrix has all entries above the diagonal zero and every diagonal entry is the same $\gamma$. The literal ordinary weight row is the archived covector composed with interpolation; no equality between two distinct individual weights is asserted.
3. **Interpret the 2,399 scalar identities as rooted-tree operations.** The [exhaustive original-role theorem](../sdirk-nine-thirteen-graded-roles-native/README.md) is about finite scalar expressions. Here the fourteen coordinates represent the thirteen stage coefficients and one affine coordinate. The attachment of a right subtree of size $j$ first uses the genuine weighted stage action $jA$, then uses the site's product, while its affine coordinate is carried multiplicatively. For grades $1,\ldots,4$ the stored columns have checked forward and join formulas. For grades $5,\ldots,9$ the stored rows annihilate every small/small boundary and their pulls through the two possible orientations lie in the previous row span. The two orientations are not silently exchanged: on one side the varying column passes through the stage matrix so its transpose must also be present. This supplies the input of the [generic rooted-tree induction](../sdirk-nine-thirteen-half-bank-native/README.md), not an assumption that its generators are a basis. The degree-nine terminal row compares the *ordinary weighted stage output* to the affine coordinate. The same argument at each earlier grade gives the corresponding lower-order conditions. Thus the actual archived rows satisfy every original tree condition of order at most nine. The Lean induction applies to every literal rooted-tree presentation, so it needs no assumption that an externally enumerated list of 486 unordered representatives is complete.

The [real witness](../../lean/RKCert/ReviewedNative/SDIRK9ThirteenRealWitness.lean) specifies the stage and weight arrays. The [fresh upper-only import](Consumer.lean) derives an ordinary positive-diagonal lower-triangular real thirteen-stage matrix of order nine without importing a competing-tableau lower bound.

## Independent coefficient bridge

The [ordinary archive](../sdirk-nine-thirteen-real-upper/README.md) records a dimensionless strict matrix $N$, block weights and clock quadratics. The graded proof uses a common scalar dictionary. `archive_bridge.py` implements addition and multiplication in the rational bivariate quotient directly, without importing the bank code or calling an algebra system. It checks every one of the 169 scalar matrix entries via $(7q+2)A=I+N$, the 13 dual weight coordinates (using the two literal trace formulas), all five archived quadratic products and sums, every graded row sum, the physical seed and the rational shares of all 641 labels. There is no denominator inversion in a stage row. The bridge supplements the native proof and does not derive characteristic zero from a finite-field test.

```sh
python3 -Bu archive_bridge.py ../sdirk-nine-thirteen-real-upper/tableau.json.gz FULL.json.gz PRIMITIVES.json.gz > archive-replay.txt
cmp archive-replay.txt archive-exact.txt
```

Generate the two ledger inputs using the sibling [role packet](../sdirk-nine-thirteen-graded-roles-native/README.md). It can likewise produce a fresh native role build directory. The final replay must use only the pinned Lean 4.36.0 binary and its independently obtained Mathlib/package object directories, not another RK project object directory.

```sh
python3 -Bu replay.py plan > "$d/upper-plan.txt"
cmp "$d/upper-plan.txt" closure.txt
python3 -Bu replay.py run --lean "$FULL_LEAN_4_36" --mathlib-path "$MATHLIB_PATH" --role-build "$d/roles" --build "$d/upper" > "$d/upper.log"
cmp "$d/upper.log" native-exact.txt
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
```

The build directory must begin empty. The replay accepts precompiled RK project objects only for the full pinned output closure of the earlier role-discharge theorem. It compiles every additional project module, including the rooted-tree stage definitions and the fresh consumer. The printed plan is checked against the complete source-hash manifest. Each compiler invocation is serial with a hard 30-second timeout; any warning, source error or proof placeholder stops the run.
