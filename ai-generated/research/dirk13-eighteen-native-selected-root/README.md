# Native selected real Jacobi root for the literal DIRK13 construction

`D13RationalRoot.exists_selected_root` proves, unconditionally
over the actual real numbers, that the three selected quadratic
branches have the common Jacobi root needed by the
[real eighteen-stage mathematical tableau](../dirk13-eighteen-repeated-pair-real/README.md).
The two equations in its conclusion are literal six-site signed
weighted sums of the displayed integer polynomials `J5` and `J6`.
Each weight is the actual clock divided by the product of its
head and the five ordered clock differences. This packet is
the real scalar root, not a completed native physical tableau
or a new stage bound.

The
[stock interval packet](../dirk13-eighteen-native-rational-root/README.md)
kernel-checks the finite arithmetic and all reciprocal guards on
the dyadic box of radius 2^-90. This companion then:

1. Interprets the finite arithmetic in the reals. The interval
   proof yields exact *two-point* linear expansions, so no
   differentiability hypothesis is introduced.
2. Applies the complete-space Banach theorem to the actual
   preconditioned map. The exact nonzero left inverse cancels
   the preconditioner. The resulting rational-circuit root is
   unique in its small closed box.
3. Checks all 583 individual real register expressions using
   symbolic one-step opcode lemmas and exact kernel-decided finite
   addresses. These identify the nested head expressions,
   the six clock/weight products, and the literal Jacobi formulas,
   independently of the interval enclosures.
4. Selects the three physical minus-square-root branches of
   the quadratics: for each paid quadratic at a root `z`,
   the strict sign `2 a z + b < 0` selects
   `(-b - sqrt(b^2 - 4ac))/(2a)`. In particular the sixth
   amplitude has positive leading coefficient and strictly positive
   radical discriminant. The remaining three coordinates in the
   reused eight-coordinate box have identity residuals.

No numerical approximate root or preconditioner is a hypothesis.
Generation uses the checked formulas in the original mathematical
packet and the mechanically reused real proof templates of the
[ERK11 real root](../erk11-seventeen-native-real-root/README.md).
No prebuilt proof objects are necessary for a cold replay.

## Replay

Use Lean 4.36.0 with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Python 3 with
SymPy 1.14 and mpmath 1.3. Set `LEAN_PATH` to the matching
Mathlib and Mathlib dependency library directories. From here:

```sh
python3 -B build.py /tmp/dirk13-selected-root-build --lean /path/to/lean
```

The 33 generated native modules are replayed serially. Adding the
four real quartic-density roots, the native scalar quadrature,
the restored physical reverse matrix, and the order-13 endpoint
are subsequent steps. The new axiom audit is in
[`native-replay.txt`](native-replay.txt).
