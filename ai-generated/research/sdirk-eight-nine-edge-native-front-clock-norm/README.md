# A division-free norm of the front fourth clock

Take a common-diagonal lower triangular tableau of order eight over a characteristic-zero field, with nonzero diagonal and at most ten stages. Assume an active chain of nine strict edges; choose its physical frame. The fourth physical clock, divided by the diagonal, satisfies a quadratic obtained by eliminating the rear clock from just the strict and mixed-mass word equations. This part needs no hypothesis on the quadratic stage defects.

If every quadratic stage defect is nonzero, the same fourth clock satisfies a sextic produced by the actual forward defect and shared quartic laws. Its two cofactors are evaluated from the original Legendre matrix. All three donor factors are retained. The new theorem eliminates the clock without assuming any minor has full rank, the fourth-row slope is nonzero, the two openings differ, or the fourth clock avoids an old donor.

Explicitly, write the quadratic as a+bX+cX². The scaled clock Y=cX satisfies Y²+bY+ac=0. For the sextic F, reduce the integral expression with coefficients F_i c^(6-i) in the variable Y to r+sY. Then N=r²−brs+ac s² vanishes. The proof does not divide by c, even when the leading coefficient vanishes on the actual tableau.

The native conclusion is N(g,u,v)=0, for the two original opening ratios u and v. The integral definition of N commutes with arbitrary coefficient-ring maps. This is a necessary condition, not a new stage lower bound or a proof that all of these tables are impossible. The separate exact arithmetic note `sdirk-eight-equal-openings-single-clock-row-finite` proves finiteness of the possible diagonal on the equal-opening subclass; its section arithmetic is not asserted as a Lean theorem here. The physical necessity theorem does not require equal openings.

## Replay

The delivered Lean 4.36.0 endpoint prints the dependencies of sixteen theorems; none uses a nonstandard axiom. `closure.txt` contains the SHA-256 of every repository source in its transitive dependency closure. Mathlib must match the stock Lean version. From this directory, `python3 -B replay.py plan --repo /path/to/RKResearch` prints the pinned closure. To rebuild it serially from source into a fresh output tree:

    python3 -B replay.py run --repo /path/to/RKResearch --lean /path/to/lean --mathlib-path "$MATHLIB_LEAN_PATH" --build /empty/build >observed.txt
    cmp observed.txt native-exact.txt

Repository object files must not be included in the external Mathlib path. The runner recognizes only the exact preexisting GradedProducts diagnostic; no new diagnostics are accepted.
