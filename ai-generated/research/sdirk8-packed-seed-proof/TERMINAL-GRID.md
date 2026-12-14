# An integer-grid proof of the primitive terminal product

The terminal product is too large for the earlier single packed check.
Instead, check the identity
\[
 C_0(x)E_0(x)-P(x)Q(x)-\tau_0=0
\]
at the 55 integers from \(-27\) to \(27\). The residual has degree at
most 54. The [shared checker](src/RKCert/ReviewedNative/IntegerPolyGridObservation.lean)
proves that these exact integer observations suffice. It uses synthetic
Horner division and cancels nonzero differences only over the integers.
The resulting root identity holds in any commutative ring. It does not
use a finite-field rank test, numerical sampling, or a real-root sign.

The [terminal observer](src/AuditSDIRK8PrimitiveTerminalGrid.lean)
assembles five batches of 11 observations. Each gate imports only the
checker and the required coefficient data. The generated theorem
PrimitiveCTerminal.terminal_read_checked certifies the primitive
product at a root of \(P\). It does not identify \(E_0\) with the
actual legacy factors, restore the positive scales, certify the
reciprocal, or select a real root. Both Lean 4.34.1 and 4.36.0 passed
the [exact replay](TERMINAL-GRID-REPLAY.json).

## Replay

Use the [grouped product setup](PRIMITIVE-C.md) to generate the seed and
C data and prepare the same-pin Lean artifact tree. Then, in that
workspace, generate the terminal data, five gates and final theorem.
Use the existing python-flint setup, without optimized Python mode.

~~~sh
G="$WORK/src/RKCert/ReviewedNative"
TARGS=("$DATA" "$G/SDIRK8PrimitiveCData.lean")
python "$PACKET/export-primitive-terminal-grid.py" "${TARGS[@]}" > \
  "$G/SDIRK8PrimitiveTerminalData.lean"
for i in 0 1 2 3 4; do
  python "$PACKET/export-primitive-terminal-grid.py" "${TARGS[@]}" --gate "$i" > \
    "$WORK/src/TerminalGridGate$i.lean"
done
python "$PACKET/export-primitive-terminal-grid.py" "${TARGS[@]}" --complete > \
  "$WORK/src/TerminalGridComplete.lean"
replay_modules RKCert/ReviewedNative/IntegerPolyGridObservation \
  AuditSDIRK8PrimitiveTerminalGrid RKCert/ReviewedNative/SDIRK8PrimitiveTerminalData \
  TerminalGridGate0 TerminalGridGate1 TerminalGridGate2 TerminalGridGate3 TerminalGridGate4 \
  TerminalGridComplete
~~~

The regular Horner calculations peak below 11,000 bits per integer
comparison. All generated coefficients and gates are untracked. The
receipt records the exact source digests for reproduction.
