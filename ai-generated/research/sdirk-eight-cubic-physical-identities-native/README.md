# Two physical cubic identities at strict width ten, without a weight-support assumption

Let A be a lower triangular Runge–Kutta tableau with common nonzero diagonal g over a characteristic-zero field, with a positive number of stages at most ten. Assume the original tableau (A,b) has ordinary order at least eight. Write c = A1, C = diag(c), N = A − gI and d = 2Ac − c², with coordinate powers. Let y be the first chronological row with cᵧ ≠ g; the theorem proves there is one. Put x = cᵧ. In the original physical coordinates,

```text
g²(C − gI)d = {2[gx + (x−g)g] − x²} Nd,
       2A(c²) = A(Ac) + C(Ac).
```

The theorem is `RKResearch.Certified.Graded.CubicReads.physical_identities`. No entry of b is assumed nonzero; neither graph depth, distinct clocks, nor real positivity is assumed. These identities are not inferred by dividing a signed row by its output weight. This formalizes the forward algebra behind the [single-first-level proof](../sdirk-eight-depth-seven-single-first-level/); it is not a theorem about a particular depth or a new stage-count bound.

## Why two physical rows suffice

1. Let F₃ be the true zero-profile rooted-tree space through grade three and Eⱼ the physical tree span at grade j. The certified grade-three splitting and parity floor give dim E₃ = 4 + dim F₃ ≥ 6. The nonsingular rank steps give dim E₅ ≥ 3 + dim E₃ and dim E₇ ≥ 1 + dim E₅. Because dim E₇ ≤ 10, this proves dim F₃ = 2. The separate rank theorem works for nonsingular lower triangular matrices with diagonal entries that can vary.
2. The first three quadrature moments preclude a constant clock. In a row whose strict predecessors take a common value u on a column v, (Av)ᵢ = gvᵢ + (cᵢ − g)u. Applied at the initial row and at y, this computes the literal values of d and Nd, both in F₃. The two-by-two evaluation matrix is triangular with diagonal g² and (x−g)g², neither zero. Hence vanishing at both coordinates detects zero throughout F₃.
3. The difference in the first assertion and the column 3A(c²) − c³ − Ad − Cd both have zero polynomial profile through grade three. The literal row calculation gives zero at both coordinates. Two-coordinate detection proves that the columns vanish everywhere. Expanding d and cancelling 2 gives the second identity.

## Replay

From the canonical packet directory, with release Lean 4.36.0 and its pinned Mathlib/package path excluding all project artifacts:

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The independent Python check generates all rooted trees through order four and reads their forest-factorial-normalized columns on 560 integer chronological matrices with repeated initial clocks admitted. Both differences vanish through the entire matrix in every fixture whose exact rooted defect space has rank two. A larger-rank fixture fails a global identity despite passing the two early readings. These fixtures are not asserted to have order eight; the order-to-rank implication is native Lean.
