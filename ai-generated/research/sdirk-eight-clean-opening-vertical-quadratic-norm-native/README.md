# Clean opening: quadratic norm exclusion of the two vertical form pairs

This packet verifies the small arithmetic portion independently of the large
original vertical-end dispatcher. Its endpoint is **not** yet an original
tableau, valuation, or unrestricted stage-count theorem.

For an ascending integer bivariate Horner word $p(g,v)$, suppose
$1+2v-v^2=0$. Reduce in the second variable to $a(g)+vb(g)$. Starting
from $(0,0)$, the Horner step for the next coefficient $f$ is
$(a,b)\mapsto(f+b,a+2b)$. Consequently
$$
p(g,v)=0\quad\Longrightarrow\quad
a(g)^2+2a(g)b(g)-b(g)^2=0
$$
over any commutative ring. No division, nonzero hypothesis on either
coordinate, or choice of square root is used.

Apply this to forms 0 and 1 of each already-published vertical sextic
projection (the strict-mass and strict-clock pairs). The resulting two
norms have degrees (32,34) in the One chart and (28,30) in the Two chart.
Characteristic eleven retains the degree of the first norm in both
charts, with nonzero top residues 1 and 5. The first exact integer
packing check identifies its literal list with the norm circuit. The
second proves a small represented-numerator inverse identity in the entire
quotient of that literal polynomial, using the other actual norm circuit.
The existing characteristic-zero transfer theorem therefore excludes a
common zero of those two original forms on the clean quadratic. No
actual field element is assumed to have a reduction, and no diagonal
resultant, slope, or ratio projection is used.

The generator reads only the two pinned historical form files. It
reconstructs the exact list and the residue-field Euclidean inverse,
checks the integer correction and packing bounds, and reproduces both
accepted Lean source files byte-for-byte. The local inverse arithmetic
uses recursion depth 2048; no heartbeat escalation or native_decide.
There are four new source files including the audit and one unchanged
historical data file rebuilt in the check. The accepted check took
6.701, 1.805, 5.226, 5.041 and 2.054 seconds per module; the measured
largest RSS was 1,377,036 KiB. The audit reports:
- QuadraticNorm.norm_read_zero: propext, Quot.sound.
- One.clean_forms_excluded and Two.clean_forms_excluded: propext,
  Classical.choice, Quot.sound.

The data and ancestor source hashes refer to the immutable public parent
2485ab5ea9f55e5a7365755b821ea9a8987ed56d. Historical inputs are read from
that Git revision, not from a later checkout. No original source or
old certificate manifest has been rewritten.

Replay with the stock pinned Lean 4.36.0 and mathlib cache:

    python3 -B replay.py --repo REPO --lean LEAN --library-root REPO/.lake/packages --ancestor VERIFIED_OVERLAY --verify-only

For a fresh independent check replace --verify-only by --output NEW_DIRECTORY.
The 55 ancestor artifacts and all direct stock families are byte-checked.
The historical build engine is obtained at its pinned Git revision, with
serial 30-second/3-GiB per-module limits. Both generated witnesses, the
80 final artifact hashes and exact three-name standard-only audit are
verified. Reuse the already verified ancestor overlay; no old source
tree or numerical table is copied into this packet.
