# Native physical third-vertical calibration and fourth-clock forcing

This strengthens the [cleared fourth-square](../dirk13-vertical-fourth-gate-native/README.md).
The new Lean theorem `true_fourth_from_six` does **not** assume any
computed clock table, primitive coefficients, folded matrix, fourth-stage
formula, or determinant factorization as input.

At three chronologically ordered physical rows the scalar/head pair is
on the line (1,1/2) at y=1, on (1,g) with g≠0 at y=t, and on (0,1) at
y=u, respectively. Each physical scale may be arbitrary nonzero. The
first two sites and u are distinct. Until the next candidate scalar row q,
all previous physical observations belong to these same respective lines
or are entirely zero; they may be staggered, signed and repeated. A zero
pair at any numerical location is permitted. N is genuinely lower
triangular. The only global read data are FOUR scalar monomials 0–3 and
TWO signed head monomials 0–1. Their true correction profiles have the
usual affine/quadratic degree bounds. For a fresh proper q with v_q≠0,
the conclusion is

    (t²−6t+1)y_q + 2t(t+1)=0.

The field need only have nonzero 2 and 3 and its indicated half. In
particular no numerical ordering or nonzero assumptions on all scalar
weights are made.

**Why samples suffice.** Let S=(Y−1)(Y−t) and let p interpolate
(Y−u)h/v on the first two scalar observations only. `three_paid` derives
true corrected reads for vS, YvS, h(Y−u)−vp from those six monomials.
All three physical inputs vanish on the entire old prefix. At the two old
scalar samples the degree-one K=TS satisfies g_i K=−JS; at the head-only
sample K(u)=0. Even before dividing by 3t−1 or t−3 these give

    3(u−1)K(X) = (3t−1)(X−u),
    2(3t−1)(t−u)g = t²(t−3)(u−1).

`degenerate_entrances` therefore excludes t=0,3 or 3t=1 under the
actual nonzero head and distinctness hypotheses. Two other corrections
H,L have degree at most two. The same null inputs give g_i H=C,
g_i L=Jp at the two scalar labels, and H(u)=L(u)=0. `true_samples`
derives these equalities without dividing by the vertical scalar zero.
`calibrated` uses ordinary three-point interpolation to identify all
eight scaled entries (including the true integrated linear p).
At q the same physical diagonal now pays the three nonzero reads;
`next_raw` gives their equations, and the independent native cleared
fourth square forces the displayed conclusion.

This is a complete native implication on a specific chronological
entrance, not an end-to-end proof of the order-13 lower, of the finite
fifth-parameter catalog, or of the behavior of a fresh zero q.
After building the predecessor normalizer, general signed chronology
and VerticalFourthSquare into D for one stock Lean release, run
`LEAN_PATH=D lean -j 1 PrefixCalibration.lean`. Four release transcripts
are included, with only the standard three logical axioms.
