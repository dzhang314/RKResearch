# Exact replay correction for the constant-multiplier fixed-cubic exit

The [constant fixed-cubic packet](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-constant-complete/README.md) remains **valid with unchanged scope**. Its historical proof and all checksummed bytes are retained. This append-only checker repairs a language-level issue in that packet's finite-place replay.

In python-flint 0.9.0, the scalar `fq_default(0)` is true in a Python Boolean context. Zero-polynomial truth behavior is separate. The historical checker correctly tested actual raw and retained obstructions with explicit nonzero comparisons, but incorrectly used bare scalar truth values for some guards and for the count of individual raw residuals. This matters because the guards must establish good reduction, not merely the ability to finish a residue calculation.

The exact source pin is verified before replay. The following checks now use explicit `!= 0` on each scalar:
* \(P(p),P(q),p,q,p-q\); \(t,A_0(t),2(A_0(t)+tP(p))\);
* \(p-2u,u-t,u-p,t-p,P(t),P(u),q-t,q-u\);
* the deflated quadratic \(M\) at \(0,t,u,p,q\) and at each of the three fixed denominator roots;
* the quiet raw-eleven factors \(\phi(q),q,q-p\);
* all three individual actual raw-eleven grade-six residuals, as well as the original nonzero-at-least-one assertion.

The corrected replay passes every unchanged arithmetic count, including all three raw residuals nonzero on **each of 240** candidate blocks, all 40 quiet raw gates, and all 80/80/160 retained gates. Every declared unit/noncollision check now actually executes as intended. The mathematical proof and conclusion are unchanged; this does not alter the unrestricted real ERK12 interval **19–20**.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
