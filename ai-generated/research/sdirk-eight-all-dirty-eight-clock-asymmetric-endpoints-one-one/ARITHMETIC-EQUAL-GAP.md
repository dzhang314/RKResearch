# Different visible D, equal actual arithmetic gaps: both reflected placements excluded

**Result (2026-11-28).** Over every characteristic-zero field, no all-dirty strict ten-stage SDIRK tableau of rooted-tree order eight with exactly eight distinct clock labels has D/S endpoint multiplicities, one doubled label in each literal end triple with different visible doubled labels, genuine arithmetic openings at both ends, and equal actual gaps in the respective forward and reflected directions. Both placements of the other doubled label and both necessary residual-scale signs are covered. The result assumes no ordering of the coefficient field. Constant \(F\) and lower-degree front fits were excluded separately, so the new exact arithmetic computation treats the remaining genuinely affine \(F\). Unequal gaps and the rear-star high/high intersection are not included.

## True reflection of the measured quadratics

Use the [eight-clock asymmetric ingress](FRONT-ARITHMETIC-OTHER-CONSTANT.md), now allowing genuinely affine \(F\). Write \(a=-h,b=h\) for the literal physical endpoints, with \(a\) doubled and \(b\) singleton. Let the actual front gap be \(u\) with \(x=a+u,z=a+2u\). Equal reflected gap means the literal rear positions are \(b,-x,-z\) in that actual reflected order. For rear A2, the other doubled label is \(d=-x\) and the singleton is \(y=-z\); for rear A3 the roles are \(d=-z,y=-x\). These are separate physical placements, not a permutation of the method. All six visible clocks are distinct by hypothesis and singleton uniqueness.

The true front residuals are \(1/2,\kappa(u)/2,q_{\rm tap}(u)/2\). They agree with the true **reflected** residuals on the negated rear grid because the reflected gap is the same \(u\). Hence the quadratic front interpolants \(\Phi,T\) of \(L_4/g,g\) and their reflected counterparts satisfy \(\Phi_R(t)=\Phi(-t)\), \(T_R(t)=T(-t)\) by uniqueness and evenness of \(L_4\). This does not assert that the full tableau equals its reflection.

Let \(\lambda\ne0\) be the physical residual scale, \(J=B\lambda\ne0,\ \mu=J\lambda\). The three original paid rear quartic reads are equivalent to
\[
 \Phi(-t)=\lambda\Phi(t)-JT(t)+J\lambda T(-t).
\]
Replacing \(t\) by \(-t\) in this identity and combining the two gives
\[
 (1-\lambda^2)\bigl(\Phi(t)+J T(-t)\bigr)=0
\]
without any division. If \(\lambda^2\ne1\), the quartic \(L_4+J T(t)T(-t)\) is even and vanishes on all six distinct paired clocks because it vanishes on the three actual front clocks. Its degree is at most four, so it is identically zero, giving \(L_4=\Phi T\). This is impossible by the [independently replayed pure split proof](AFFINE-ARITHMETIC-LOW-PURE.md). Therefore \(\lambda=1\) or \(\lambda=-1\).

For \(\lambda=1\), the odd coefficient equation is \(\Phi_1=JT_1\), and \(A_2=\Phi-JT\) is even. If \(T_1=0\), then both \(\Phi,T\) are even; \(L_4-\Phi T\) again has the six distinct roots and is identically zero, already excluded. Therefore the positive parity pivot is genuine. For \(\lambda=-1\), the two even coefficient equations are \(-\Phi_0=JT_0\) and \(-\Phi_2=JT_2\); \(A_2\) is odd. The nonzero pivot \(T_2\) follows from the [actual low-degree front-fit exclusion](AFFINE-ARITHMETIC-LOW-PURE.md), which holds for both of these reflected phases. Neither parity rank loss is silently omitted.

## Exact reduced rows and coefficient fibres

Use the actual graph \(gM=N\) on the four measured singleton clocks. Obtain
\[
 \bar M=\lambda M=\operatorname{interp}_{b,y}\bigl(2N(b),N(y)/r_y\bigr),
\]
where \(r_y\) is the nonzero reflected residual at \(y\). The two front graph rows are \(g_x\bar M(x)=\lambda N(x)\) and \(g_z\bar M(z)=\lambda N(z)\). Form the true trace from \(\bar A_2=\lambda\Phi-JT,\ \bar D_3=f\bar A_2+D\bar M\). Clearing the actual parity pivot \(j_1\) in \(j_0=Jj_1\) yields its necessary cleared row. In the negative case the complementary even entry supplies a fourth row. The replay verifies denominator support using only actual phase guards, distinctness, and nonzero pivots. It also guards the two distinct residuals at each doubled label: \(J+4\lambda L_4(a)\ne0\), and \(J\lambda r_d^2+L_4(d)\ne0\). These follow from the two-root product of the original paid quartic at that doubled label.

The exact \(u\)-resultants give the following retained \(h\) degrees:

| Rear placement | \(\lambda\) | Exact common \(h\) degree | Irreducible degrees and multiplicities |
|---|---:|---:|---|
| A2 | \(1\) | 57 | \(12,15,24,3^2\) |
| A2 | \(-1\) | 0 | unit |
| A3 | \(1\) | 33 | \(12,15,3^2\) |
| A3 | \(-1\) | 0 | unit |

Repeated powers refer to irreducible polynomial factors. In the two positive cases, the simple finite places with a retained nominal \(u\)-degree and a unit joint gcd eliminate the other factors. The A2 degree-24 and A3 degree-12 factors use a stable degree-one cap together with the exact linear subresultant support in the true guard \(L_4(d)\ne0\). At each of these two factors the candidate linear polynomial's nonzero slope and the exact homogeneous remainders in **all** required rows and the true guard are checked in \(\mathbb Q[h]/f(h)\). A residue zero of a guard alone is not used as a characteristic-zero contradiction. The stable finite places allow all algebraic residue extensions, since the full nominal degree makes the actual clock coefficient integral in the chosen place.

## Replay

Python 3, SymPy 1.14 and python-flint 0.8; the optional `RK_MP_LIB` is the same guarded exact CRT backend as in earlier packets:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_equal_gap.py

This is an exact arithmetic certificate with separately tracked native parity gates. No numerical stage bound or general unequal-gap conclusion follows.

The independent [core Lean proof](../../lean/RKCert/Research/SDIRKEightArithmeticEqualGapCore.lean) checks the two-reflection identity and the resulting parity when the scale squares to one, without any division. It passes Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
