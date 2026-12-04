# Reflection of the three original clock matrices

**Status.** Exact arithmetic over the integers passes. This is an exact-arithmetic note, not a Lean-native proof. No compiler run or axiom audit is asserted here.

Let a ten-stage lower-triangular Runge–Kutta tableau over a characteristic-zero field satisfy order eight, have common nonzero diagonal g, and possess a nine-edge path ending at a nonzero output weight. Write c_i for the original abscissae, with indices 1 through 10, and u=(c₂−g)/g. If c₂+c₉=1, then

    D(g,u) = 0   or   c₄+c₇=1.

D is the same primitive repeated carrier factor of bidegree (7,6) as in the earlier equal-opening analysis. This does not assert that D is nonzero, exclude its component, assume symmetry of the full tableau, or establish a stage lower bound. In particular this dichotomy, unlike the finite-diagonal result from the quartic, needs no all-dirty hypothesis.

## Why the alternative occurs

Use B,T,C for the 3-by-3 original integral mass, strict, and clock matrices. Interchanging the forward and rear opening ratios transposes B and T and changes the transpose of C into B−C. The exact check compares all 27 polynomial entries over ℤ[g,u,v]. These symmetries pass to the bilinear clock rows before imposing equal openings. On setting v=u, the scalar combination of twice the marked clock row minus the mass row is alternating between the two fourth abscissae. In particular its value at a=c₄ and d=1−c₇ is a scalar times a−d. This follows by subtracting a bilinear form from its flipped form, not by dividing by 2; the identity is valid over all commutative rings.

For the original coefficient normalization that scalar is exactly

    −112 g² u³ (u−1)²(u−2) D(g,u).

The source reproduces the equality against the actual native word tables, then independently compares all 12 coefficients of the old integer rows: the old rows are 16 times the native rows and have factor −1792 instead. D has 46 coefficients, and the largest coefficient needs 21 bits. The integer-expression comparison has maximal diagonal input degree 11 and absolute coefficient majorant 42,112,408,027,392 (46 bits).

## What is cancelled, and why

The raw product identity only needs the two genuine bilinear row evaluations. For the physical disjunction:
1. The common diagonal is nonzero by strict SDIRK, and 112 is nonzero in the characteristic-zero field.
2. Order eight, width at most ten and the original nine-edge chain imply that the front shift is nonzero (the native Frame.ends theorem).
3. The same width, lower triangularity, order and original chain, without any defect hypothesis, exclude front shifts equal to g or 2g (the native no_vertical_end_on_nine_edges theorem). Thus u, u−1 and u−2 are all nonzero.
4. Equivalently, the square of the multiplier g²u³(u−1)²(u−2) is the already-proved nonzero two-ended ratio guard at equal openings. The new proof only cancels that multiplier and −112. The absence of zero divisors gives the stated disjunction. D is not cancelled.

At width ten, chronological labels identify the zero-based sites 1 and 8 with the second and ninth physical stages, and 3 and 6 with the fourth and seventh. Equal normalized openings mean precisely c₂+c₉=1. Run the arithmetic with RK_NATIVE_DIR set to ai-generated/lean/RKCert/ReviewedNative, Python 3 and python-flint 0.9.0. The relative neighboring public research packet supplies the old-row normalization comparison.

From the root of the Git checkout, verify the 17 public sources with `sha256sum -c PATH/TO/SOURCE-SHA256SUMS`, then run `RK_NATIVE_DIR="$PWD/ai-generated/lean/RKCert/ReviewedNative" python3 -B PATH/TO/reflection.py` and compare stdout byte-for-byte to reflection-exact.txt.
