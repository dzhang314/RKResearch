# Strict SDIRK7 A/A: exact normalized whole-fiber replay

This packet completes the literal local arithmetic layer of the guarded
A/A exclusion. It consumes the **same 17 factor witnesses**, not a
new resultant, a new choice of \(Z\), or approximate real roots.

## Exact statement

`actual_guarded_AA_no_order_of_all_fiber_replays` starts from the
original ordinary `HasOrder 7 A b` on a literal \(8\times 8\)
lower-triangular matrix, with a common nonzero diagonal \(\gamma\).
It excludes the case with visible weighted seed, eight nonzero
weights, both nonzero near taps, the four specified nonzero
stage-seed readings (indices \(1,2,6,5\), zero-based), and neither
first normalized gap equal to \(1\) or \(2\). The first-gap inequalities,
not a conjecture that all physical clocks are distinct, are the
nonexceptional hypotheses. The earlier exact arithmetic packets
handle the special symmetric sums within this chart.
No assumption about ordinary order of the reverse tableau is used.
The field may be \(\mathbb R\) or any characteristic-zero
field in Lean's `Type`.

The two explicit arithmetic structures `AAJointSReplays` and
`AAWholeFiberReplays` contain only literal Boolean equalities.
The proof uses just `propext`, `Classical.choice`, and `Quot.sound`,
with no compiler axiom. The separate optional compiled endpoint
`actual_guarded_AA_no_order_compiled` proves those equalities
using finite compiler leaves and then invokes the same physical
theorem. It retains all the physical guards above. This is not
an unguarded native eight-stage exclusion.

## What each whole-fiber test proves

For the literal residue component \(E_i=(\mathbb Z/101)[S]/(p_i)\)
let \(F_{\mathrm{mon}}\) be the actual \(F\), normalized with its
checked leading inverse. A normalized nested Horner program computes
in the **whole** monic degree-30 quotient. Its three tests check
the \(F\)-leader inverse and
\[
  H V=Z-Z_*,
  \qquad Q_3 I=1 \quad\text{in }E_i[Z]/(F_{\rm mon}).
\]
Both right sides are the literal known classes. In particular the
second is not just a unit at the selected \(Z_*\). All coefficients
of the normalized integral \(F,H,Q_3\) columns are bound via their
proved reads. The continuation lemma permits a separate high Horner
interval to be passed into the remaining low interval if useful.

The other local test, at the already paid \(Z_*\), interprets
the computed cubic inverse in the whole monic \(W\) quotient.
It checks the same literal \(4P_{\rm bare}+N\) (including the
actual chosen pencil norm) as the preceding
[normalized cubic program](../strict-sdirk7-native-aa-cubic-residue-program/README.md).
The specialized inverse of the \(Q\) leader is proved equal
to the image of the whole-\(F\) inverse, by uniqueness of inverse.
The kernel/ideal and fraction-aware exact lift are inherited
from the [scaled Z/W tower](../strict-sdirk7-native-aa-zw-tower/README.md),
including the original modulo-101 component orientation. No
integrality of the unknown tableau is assumed.

## Checked acceleration

The wide coefficient multiply attempts integer packing with
base \(2^{32}\). The product of the two nonnegative coefficient
sums bounds every convolution digit; when it is smaller than
the base, the coefficient list is decoded without carries.
Balanced positional splitting is proved equal to ordinary
packing and decoding. A supplied reversed-polynomial reciprocal
only **proposes** a quotient. The program checks no-carry for the
modulus multiple and checks **every** high remainder coefficient
is zero after subtraction. Any rejection uses the old exact
multiplication. The native soundness theorem therefore has no
reciprocal premise and checks no polynomial from sampled values.
The zero and short scalar paths also have exact typed reads.
The cubic checker shares the true six affine pairs and the
bank weights across all six short sums; neither optimization
changes the literal determinant.

The no-carry statement is independent of mod 101. The checked
Horner, short scalar, and modular reads are separate from the
finite leaves that assert a particular computation passes.

## Exact independent replay

From this directory, with Python 3 and python-flint:

```sh
sha256sum -c manifest.sha256
R="$(cd .. && pwd)"
spec="$R/strict-sdirk7-native-aa-mod101-normalization/SDIRKSevenAASpectral101Data.lean"
fixture="$R/strict-sdirk7-native-aa-zw-tower/aa-zw-certificate.json"
python3 -B "$R/strict-sdirk7-native-aa-zw-tower/check-tower-fibers.py" "$R" --verify "$fixture"
python3 -B emit-local-horner.py "$spec" "$fixture" --verify "$PWD"
T="$(mktemp -d)"
python3 -B emit-recip.py "$spec" "$T/SDIRKSevenAAFastResidueData.lean"
cmp SDIRKSevenAAFastResidueData.lean "$T/SDIRKSevenAAFastResidueData.lean"
```

This replays the actual polynomial identities over every component
by exact quotient reduction, without regenerating Bézout witnesses.
The six data modules come from the frozen witness; the independent
reciprocal check is for reproducibility and is not a native premise.

## Native replay and compiler boundary

`replay.sh stock /absolute/path/to/lean /absolute/new/build/directory`
checks the programs, data, and all 16 optional local compiler
leaves (five whole groups and eleven cubic groups); each group
runs in its own single-thread process. Use `AA_SKIP_DEG1012=1`
to omit the two isolated largest evaluations. The remaining
programs and literal data still compile. The largest two checks
took 92.9 s and 92.3 s on stock 4.36.0 in this environment.
`AA_LEAF_TIMEOUT` and `AA_LEAN_MEMORY_MB` set the per-module
timeout in seconds and Lean cap in MiB. The script requires
`LEAN_PATH` to contain the earlier stock modules.

After the stock build, with `LEAN_PATH` also containing the
already built pinned native dependency tree, run
`replay.sh native /absolute/path/to/pinned/lean /absolute/stock/build/directory`.
The structural endpoint is checked on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The other stock
release checks do **not** claim Mathlib source portability.
The only new compiler dependencies are the isolated local
`native_decide` leaves consumed by
`SDIRKSevenAAAllFiberReplaysCompiled`. The final optional
`SDIRKSevenAACompleteReplayCompiled` adds the earlier, already
isolated \(S\)-identification leaves. Both drivers print their
axiom dependencies for inspection. The separately compiled
structural endpoint has only standard axioms.

## Verification receipt

The independent exact FLINT replay verified all 17 components in
13.06 s with peak RSS 132,976 KiB. It also matched all six emitted
witness-data modules and all ten reversed-series inputs byte for
byte. The new stock program/data dependency closure was checked
on Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. All 16 local
compiler leaves were checked on 4.36.0, including the two separate
degree-1012 processes. In addition to the two largest times above,
the five-row accelerated whole group took 17.8 s and the seven-row
shared cubic group took 34.4 s in the pinned release's stock toolchain.

The pinned direct proofs were run serially with `-j1 -M2200`.
The standard-only full component/physical dispatch and both optional
compiled drivers were checked, with no placeholder axioms. See
[release order](DEPENDENCIES.md) for the already checked predecessors.
