# Certifying the stored reciprocal's numerator relation

The [integer-grid proof](TERMINAL-GRID.md) checks the terminal product
by evaluating a polynomial identity at 55 integers. The same checker
can verify the next identity without multiplying every coefficient
of \(E_0\) by its 8,362-bit scale:
\[
 F_0(x) U_0(x)-P(x)Q_E(x)-kE_0(x)=0 .
\]
Here \(U_0\) is the signed numerator list of the existing rational
seed. The checked field theorem evaluates that seed as
\(U_0(x)/D_U\). The primitive product identity itself holds at any
root of \(P\) in a commutative ring.

The [scaled grid adapter](src/RKCert/ReviewedNative/IntegerPolyScaledGridObservation.lean)
multiplies the value of \(E_0\) at each grid point, rather than
expanding \(kE_0\). Its proof identifies the resulting Boolean check
with the original one. The degree bound is still 54. Five batches
of 11 points suffice and the largest comparison uses 15,046 bits.
Replacing \(k\) by \(k+1\) fails at zero, as verified in a separate
negative control.

This does not yet identify \(F_0\) with the actual legacy divisor
factors at the selector root, restore the factor scales, or prove
that the stored reciprocal is the inverse of their product. It
does not select a real root or certify tableau order.

## Replay

Prepare the same-pin artifact tree, seed data and generated terminal
data as in the [terminal grid replay](TERMINAL-GRID.md). With the same
python-flint setup, generate the attachment data and the five gates.
Run the negative control separately from the final theorem.

~~~sh
G="$WORK/src/RKCert/ReviewedNative"
AARGS=("$DATA" "$G/SDIRK8PrimitiveCData.lean" "$G/SDIRK8PrimitiveTerminalData.lean")
python "$PACKET/export-primitive-e-attachment.py" "${AARGS[@]}" > \
  "$G/SDIRK8PrimitiveEAttachmentData.lean"
for i in 0 1 2 3 4; do
  python "$PACKET/export-primitive-e-attachment.py" "${AARGS[@]}" --gate "$i" > \
    "$WORK/src/EAttachGate$i.lean"
done
python "$PACKET/export-primitive-e-attachment.py" "${AARGS[@]}" --negative > \
  "$WORK/src/EAttachNegative.lean"
python "$PACKET/export-primitive-e-attachment.py" "${AARGS[@]}" --complete > \
  "$WORK/src/EAttachComplete.lean"
replay_modules RKCert/ReviewedNative/IntegerPolyScaledGridObservation \
  RKCert/ReviewedNative/SDIRK8PrimitiveEAttachmentData EAttachGate0 EAttachNegative \
  EAttachGate1 EAttachGate2 EAttachGate3 EAttachGate4 EAttachComplete
~~~

The [replay receipt](PRIMITIVE-E-ATTACHMENT-REPLAY.json) records strict
compilation and independent kernel replay on Lean 4.34.1 and 4.36.0.
Generated coefficient modules and gates remain untracked.
