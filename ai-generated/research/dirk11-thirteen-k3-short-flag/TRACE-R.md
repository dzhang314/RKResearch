# Recovering the marked first ghost as a bounded integral trace

Use the exact a,p₀ and the
[integral-trace argument](../dirk11-thirteen-k3-unramified-9049/TRACE-RECONSTRUCTION.md).
Let C_a=t⁹ℓ and C_p=2t³⁶ℓ⁴ be the leading-coefficient factors
that make C_a a and C_p p₀ integral. For the first ghost use the
cleared cubic F whose coefficients are computed in clock-height.py.
Each coefficient has multidegree bounded by (18,6,7) in (z,a,p₀).
Thus

    W = t¹⁸ C_a⁶ C_p⁷ F₃,     β = W r

makes β integral. Here F₃ is the leading coefficient of that
cleared cubic, formed before substituting its root r. The established
cofactor branch makes r a root in the base field K; the desired
branch is simple at the pinned 9049 residue. The same Cauchy
and trace bound as before gives

    U_r = 2t¹⁸ · 100834120317888 · (9/5)¹⁸ · U_a⁶ U_p⁷,
    |[X^i] P_r| ≤ U_r · 360 · (Σ |D360_i|) · (9/5)^359,

where P_r represents βD360′ modulo D360. At 5,216 digits the
modulus is greater than twice this bound. Newton computes r
in the degree-360 quotient with a,p₀ substituted as their exact
rational functions, and centered lifting recovers the integer
coefficients of P_r. Therefore the exact first ghost is

    r = P_r / ( W D360′ ).

As an independent control the recovered numerator can also be
reduced at three entirely different simple places. This is
exact recovery by a trace bound and simple-root uniqueness,
not a rational reconstruction heuristic. It does not check the
final tableau order identities.

The other ghosts need not be lifted at the much larger trace
precision. They are obtained by the trace formulas for the genuine
quadratic and Γ, after exact r has been installed.

## Replay

    python3 -B reconstruct_r.py 5216 --output /tmp/r-numerator.json
    python3 -B audit_r_reduction.py /tmp/r-numerator.json
    test "$(sha256sum /tmp/r-numerator.json | cut -d " " -f 1)" = "$(cat r-numerator.sha256)"

The numerator is larger than the source program; the repository
records its deterministic digest rather than including another
large integer literal. Python needs `python-flint==0.9.0` for the
first command; the audit uses only the standard library.
