# Two integral singular discs via a physical tenth-square pivot

**Theorem.** In the previously paid zero-affine regular real nineteen-stage \(F\) chart, the two integral residue pairs \((4,35)\) and \((45,27)\) at a place over 47 are impossible. In the first pair the reduced determinant of the two older silent squares is zero; a unit pivot using the physical tenth square replaces that determinant. The second pair uses the same original equations but already has a unit old pivot. The result does not cover other singular or old-label pole residues, and the unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

Keep the [original tenth quadratic](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md#3-one-exact-remaining-curve-and-a-nonzero-later-norm) and the [original symmetric moment equations](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md). The reduced \(r\)-leaders of \(F\) are respectively 43 and 18. The old head and moment frame preceding the silent-square solve has only unit inversions in both discs. The unit-led original \(B_{10}\) reduces respectively to
\[
    18(X^2+34X+35),\qquad 17(X-11)(X-7).
\]
The first quadratic factor is irreducible over \(\mathbb F_{47}\), and the second has distinct roots. The replay checks agreement up to a unit with the original lower augmented determinant after the actual old factors are divided out. Thus every actual \(X_{10}\) is integral and its reduction lies among those geometric roots.

## 1. Recover the missing old parameters from a true order condition

The three-by-three lower systems for the tenth head and its two old-donor moments are independent of the old square parameters \(k,u\). At each listed root an original subsystem has unit determinant and is consistent with all four linear rows. Consequently the true head \(V\), the old moments, and \(W=P(X_{10})-m(X_{10})V\) are integral, with the reductions determined by those unit solves. This does not impose a repeated or fictitious tenth clock.

The two old square equations are the two coefficient rows of the original silent square on the earlier late quadratic. The true tenth square is a third equation with the same unknowns. Written after the integral lower solve it is
\[
 \left(V\mathcal R_1(X_{10})-\frac32 X_{10}W\right)k
 +\left(V\mathcal R_2(X_{10})+(X_{10}-2)W\right)u
       =V^2-V\mathcal R_0(X_{10}) .
\]
Indeed the original square uses
\(\mathcal R=\mathcal R_0+k\mathcal R_1+u\mathcal R_2\) and the other coefficient is \(-3Xk/2+(X-2)u\). No equation that solved the old singular two-by-two subsystem is inverted here.

At \((4,35)\), let \(Z\) be the class of the original irreducible tenth factor. The lower determinant is \(15Z-9\). Pairing the first old coefficient row with the true tenth square gives the unit \(14-8Z\) and recovers the reductions \(k=10-3Z,\ u=2-22Z\), consistent with the other original row. At \((45,27)\) the two lower-system determinants are 25 and 11, and the old square determinant 19 gives \(k=5,u=34\) for each tenth residue. In all cases the selected two-row solve has a unit determinant, so these are reductions of the **actual** integral parameters even in a ramified extension.

## 2. The actual eleventh and twelfth rows contradict all branches

With the recovered data, the exact residue calculation constructs the physical eleventh quartic and twelfth quadratic. The eleventh leaders are nonzero in the appropriate tenth residue fields, so every actual eleventh clock is integral. In the corresponding finite quartic algebra the replay verifies units for the eleventh head and original four-row determinant, each needed original five-row solve, each nine-row grade-seven calibration, and the original quadratic leader for the twelfth. These witnesses are checked by multiplication norms and apply to every geometric root of the eleventh quartic; in particular the true twelfth clock is integral. Unit inversion and monic deflation therefore represent the same original equations after reduction, not a chosen formal lift of a singular subsystem.

The three physical twelfth square residues, expressed as the multiplication norms of their quadratic resultants over that fourth-degree algebra, are:

| \((t,r)\) | Tenth residue | Three norms |
|---|---|---|
| \((4,35)\) | \(Z^2+34Z+35=0\) | \(11Z-10,\ 20Z+19,\ -Z-21\) |
| \((45,27)\) | \(11\) | \(46,39,38\) |
| \((45,27)\) | \(7\) | \(40,29,45\) |

All are nonzero in their stated fields, including both conjugate residues of \(Z\). In an extending residue field a true eleventh clock evaluates the quartic algebra, and a true twelfth would be a common root of the twelfth quadratic and each physical square. Such a root would force its resultant to vanish under the eleventh evaluation, which is impossible for an element with nonzero multiplication norm. This excludes all roots of the original \(B_{10}\) in the two discs and does not require any assertion about the other integral singular residues.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
