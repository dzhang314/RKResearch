# Complete dispatch for the active radial genuinely affine quotient

**Theorem.** The real strict nineteen-stage aligned full-spread two-escape multiclock core cannot have \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0,\ M_3=X M_2\) with \(M_2\) genuinely affine and an \(h\)-active literal origin. This dispatch excludes **only** that active affine stratum. In particular the unrestricted real ERK12 stage interval remains **19–20**. The leaves are written exact proofs with their stated replays, not a native Lean certificate.

The [radial necessity and physical pole theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md) supplies the exact active-peer census used in the leaves. Use \(t=c_3,\ x=c/t\), the normalized marker \(P(x)=m(x)V+W\), \(m(2)=1/3\), and \(\rho=4\beta-3\) for the slope \(\beta\) of \(m\). Here an “old pole” means one of the specific normalized coordinates \(0,1,2\), not any clock previously occupied in the physical chronology. Once stages 6 and 7 are distinct, the original five-input inverse gives
\[
 P-W_0(X,0)=\bigl(m+W_{0,V}\bigr)V,\qquad
 m+W_{0,V}=-\tfrac14(X-2)(X-\rho).
\]
The first \(X-2\) factor of the numerator is earned from the actual pair at 4,5. “Canceled” refers to the remaining \(X-\rho\) factor after removing that first factor, so when \(\rho=2\) it requires true double vanishing. An uncanceled pole is never used as a regular pointwise profile.

| Mutually exclusive case | Exact original-tableau exclusion |
|---|---|
| Literal 6 and 7 share a clock | [Active paired affine leaf](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-paired-exit/README.md) |
| Literal 6 and 7 distinct; canceled pole at \(0,1,2\) | [Canceled old pole](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-canceled-old-pole-exit/README.md) |
| Literal 6 and 7 distinct; uncanceled pole at \(0,1,2\) | [Uncanceled old pole](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-uncanceled-old-pole-exit/README.md) |
| Literal 6 and 7 distinct; canceled pole outside \(0,1,2\) | [Canceled nonold pole](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-canceled-nonold-pole-exit/README.md) |
| Literal 6 and 7 distinct; uncanceled pole outside \(0,1,2\); 8 and 9 have distinct clocks | [Generic distinct eighth/ninth](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-generic-distinct-ninth-exit/README.md) |
| Literal 6 and 7 distinct; uncanceled pole outside \(0,1,2\); 8 and 9 have the same clock | [Generic same eighth/ninth](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-generic-same-ninth-exit/README.md) |

Together these cases exhaust this hypothesis, without presuming a numerical origin is absent, a truly generic pole is fixed, or a same-clock tap is zero. The [constant quotient theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-constant-quotient-complete/README.md) is a separate exclusion for either literal-origin status. An active literal origin with \(M_3(0)\ne0\), a genuinely quadratic quotient \(M_3/X\), and the silent affine or quadratic quotient remain separate. In the silent paired affine case only the [zero base heads](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-paired-zero-head-exit/README.md) have been excluded by that leaf, with the stated zero-tap condition at ninth.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
