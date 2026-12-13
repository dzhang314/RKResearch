# Canonical F on the fixed rank-two cubic

**Purpose and scope.** This is a one-shot selector for the rank-two part of the [no-old-marker pencil](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-rank-and-filled-filters/README.md#1-a-constant-marker-quotient-leaves-at-most-three-residue-pairs). Keep its actual odd affine off-filled, integral old-data and canonical characteristic-zero \(F\) guards. It does not evaluate any rank-three branch, inspect another prime, or solve a tableau. This unexecuted selector alone asserts no exclusion. Unrestricted real ERK12 remains **19–20**.

Write \(Q_t=528t^4-528t^3+180t^2-24t+1\), \(L=-40tQ_t\), and \(W=20t^2Q_t'-L\). The proved rank-two requirements in \(\mathbb F_{47}\) are
\[
 C_*(t)=t^3-10t^2+8t-7=0,\qquad r=\frac{N(t)}{D(t)},\qquad
 N=2W,\quad D=W-4tL .
\]
The rank-two derivation pays nonzero \(t,L,W,D\), the filled \(D_5(2t)\) is a unit, and \(2-r=-8tL/D\) is then nonzero. Saturate the fixed cubic by the product of precisely these guards (repeat the polynomial gcd removal until constant). This covers every allowed geometric residue at every extending place, with no use of rational representatives. A factor removed by this step fails a stated guard; no claim about lifting a surviving factor is made. For an independent small check, reducing \(L,W,N,D\) modulo \(C_*\) gives, in ascending coefficients, \((2,8,20),(9,29,4),(18,11,8),(13,3,18)\).

The [published exact curve](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md) defines \(F\) as the primitive bidegree-\((126,36)\) factor after removing \(t\) from the exact gcd \(G\) of the two tenth-square norm numerators. Extract this actual integer polynomial from the pinned prefix up to \(G\), check the exact \(t\)-division and bidegrees, and remove integer content **before** reducing modulo \(47\). This constructs the already published \(F\) up to sign; no separate modular gcd of the norm numerators is substituted for it, and no later stages, factors, minors, or resultants are run. For \(F=\sum a_{ij}t^ir^j\), take the fixed cubic quotient of
\[
                            \sum a_{ij}t^i N^j D^{36-j}.
\]
This is \(D^{36}F(t,N/D)\) at all paid roots and did not invert anything in the quotient. The assertion that the published \(F\) vanishes on the actual characteristic-zero tableau implies the displayed residual vanishes at every actual residue in this scoped chart. It follows that the surviving residue support is bounded by the gcd of the residual and the guarded cubic. A constant gcd excludes rank two in this scope; a nonconstant gcd is only a necessary residue support.

The only non-small work in this selector is reconstructing the already pinned exact polynomial \(G\), not a new tableau search. The final arithmetic takes place solely in a quotient of degree at most three, using at most \(127\cdot37\) monomials and arrays of powers to exponents \(126,36,36\). The strict suggested cap is one 30-second wall-time invocation. If terminated or if a guard fails, record only what was observed; do not run other parameters or interpret a partial output as a result.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 30s python -B replay.py
