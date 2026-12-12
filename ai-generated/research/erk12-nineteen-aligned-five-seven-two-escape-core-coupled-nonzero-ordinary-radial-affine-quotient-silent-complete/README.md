# The silent affine quotient is impossible; only genuine cubic markers remain

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), an \(h\)-silent literal origin cannot have \(M_3=XM_2\) with \(M_2\) genuinely affine. In combination with the other pinned shape exclusions, the same real core can only survive with \(M_3\) genuinely cubic. This is not a closure of the genuine cubic case or any different core. The unrestricted real ERK12 interval remains **19–20**. Written characteristic-zero proof and exact replay, not native Lean.

## 1. Detect the true bad harmonic component without square recovery

The prior [canceled-pole and exceptional-field exclusions](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-canceled-pole-fields/README.md) leave exactly the irreducible degree-23 factors \(\texttt{192fce8a490a}\) and \(\texttt{5ffca749504e}\) in the old scale guard. The original chronology is distinct harmonic sixth/seventh \(S,L\), and distinct nonzero nonharmonic eighth/ninth \(y,z\) with zero adjacent tap. Set \(j=SL\), \(e=S+L\), \(Q=X^2-eX+j\), \(\xi=(e-2)/j\), \(\pi=yz\). Both original receiver secants from the pinned regular-scale proof hold before using old square recovery:
\[
         \mathcal T=X^2-(2+\xi\pi)X+\pi=(X-y)(X-z).
\]
All operations constructing \(\pi,\mathcal T\) from \(t\) and the actual leftover harmonic root \(r\) have the required units at the places below. In particular the original marker pole is truly uncanceled there, not just absent from a fitted model.

The replay takes cubic norms in the reciprocal harmonic algebra of that proof. Then:

| Scale field | Geometric expression | Degree of reduced norm numerator/denominator | Primitive denominator hash prefix |
|---|---|---|---|
| \(\texttt{192fce8a490a}\) | \(\mathcal T(1)\) | \(23/23\) | \(\texttt{ca456175e975}\) |
| \(\texttt{5ffca749504e}\) | \(\pi-j\) | \(23/33\) | \(\texttt{b4adb7b0b3dd}\) |

In each row the primitive norm numerator is exactly the indicated scale factor; the denominator is coprime to it. For the first factor the good place \((p,t)=(67,14)\) has \(r\) residues \(10,12,54\) with \(\mathcal T(1)\) residues \(0,61,62\). For the second the place \((47,36)\) has \(r\) residues \(6,17,20\) with \(\pi-j\) residues \(11,40,0\). In each field, the scale factor has unit leader and the indicated simple scale root. The harmonic cubic has unit leader, constant term 2, and three distinct simple residue roots, so every exact harmonic component is covered, with integral nonzero \(r\). The old-coefficient reconstructions used in computing these norms have units in each of those three components. They do not invert the old square determinant.

The vanishing exact norm gives an exact harmonic root with vanishing indicated geometric expression in a splitting field over \(\mathbb Q[t]/(F_*)\). Under an extension of the chosen place that root must reduce to the unique listed zero. Any actual leftover root reducing there equals that exact root by uniqueness of the simple lift for the harmonic cubic. (Divide the difference of cubic values by the difference of two roots with the same residue; the quotient reduces to the unit derivative.) Thus the geometric expression vanishes **exactly in that actual component**. This argument is insensitive to which real embedding of the irreducible scale field was used. At the other two components of each field the actual old square recovery is regular. Their two old-pivot rank tests and original tenth quadratic/two square coprimality are checked at the same place, as in the ten-field proof, excluding those components.

## 2. Both exact exceptional components violate nonharmonicity

In the first field's exceptional component, \(\mathcal T(1)=0\) puts a genuine receiver at the normalized third-stage clock \(1\). Since \(N-fD=(X-1)QJ_1\), the true undivided base equation \(DV=N\) makes it harmonic if \(D(1)\ne0\). This last nonzero is checked directly at the place. The label \(1\) here is normalized \(c_3/t\), not the silent literal origin at numerical zero.

In the second field's exceptional component, \(\pi=j\) forces \(2+\xi\pi=e\), so \(\mathcal T=Q\) exactly. Both actual receivers would be at the earlier harmonic labels \(S,L\). There \(N-fD=0\) and \(D\ne0\) at both: the place verifies \(D\) and \(Q\) coprime, and the original pole is uncanceled. Thus both heads are harmonic, again impossible. This component of old square recovery has rank **zero**, not rank one: when \(\mathcal T=Q\) its anchor square equations and the two coefficients of their right-hand sides vanish as residuals modulo \(\mathcal T\). Earlier references to “two rank-one fields” were shorthand for loss of rank and should not be read as an equal-rank classification. Nothing in the present proof needs a solution or an inverse of either singular square system.

The last two scale fields are therefore impossible. The earlier exclusions already cover paired sixth/seventh, same-clock eighth/ninth when sixth/seventh differ, ordinary scales, the stated ten exceptional factors, and both canceled-pole fields. Together they exhaust the silent genuinely affine quotient in the stated core.

## 3. Exact scope of the marker taxonomy

The [radial structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md#3-both-nonradial-affine-shapes-are-impossible) gives \(X\mid M_3\) for an \(h\)-silent literal origin. Thus for the stated coupled radial core the complete list of degree-at-most-two shapes is now covered:

* Constant \(M_3\), including zero: [constant-marker exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-constant-M3-exit/README.md).
* Degree one with zero intercept: [constant-quotient exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-constant-quotient-complete/README.md), either origin status. Degree one with nonzero intercept: [linear-intercept exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-linear-intercept-complete/README.md).
* Degree two with \(h\)-active origin: [active quadratic exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-complete/README.md). Degree two with \(h\)-silent origin: \(X\mid M_3\) and the present result.

Only degree three remains within this core, split into an \(h\)-silent origin with genuinely quadratic \(M_3/X\), an \(h\)-active origin with genuinely quadratic \(M_3/X\), and an \(h\)-active origin with nonzero intercept of \(M_3\). This taxonomy makes no claim about other cubic-image, coupling, or clock-inventory hypotheses outside the stated core.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
