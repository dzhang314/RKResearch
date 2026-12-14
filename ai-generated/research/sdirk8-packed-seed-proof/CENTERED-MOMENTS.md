# Five small checks for the centered SDIRK8 moments

The five normalized moment identities now use the same packed
expression checker. Its soundness is the existing coefficient-bound
proof; the new adapter evaluates a sum of scaled products without
building a large expanded polynomial. Each moment uses a width-960
check. The three fixed-clock moments share one read of the sum of
the two moving squared terms and one width-1,344 check for their
product. Each moving-clock moment uses only the other square.

The five normalized identities hold at a root of \(P\) in any
commutative ring. The common scale \((D/13)^8\) is restored by
multiplication and exact integer scale identities, with no
cancellation by \(D/13\) in the coefficient ring. The checks use
the existing lambda numerator and primitive squared terms. The
identification of the whole product with the original centered
moment and divisor formulas, the actual reciprocal, and the
real-root and order assertions are separate.

## Exact replay

Start with the same-pin artifacts and generated coefficient files
from the [A and M square checks](PRIMITIVE-ARMS.md) and the
[terminal grid and attachment](PRIMITIVE-E-ATTACHMENT.md).
Use the same unoptimized python-flint setup.

~~~sh
G="$WORK/src/RKCert/ReviewedNative"
ARGS=("$DATA" "$G/SDIRK8PrimitiveCData.lean" \
      "$G/SDIRK8PrimitiveTerminalData.lean" "$PACKET")
DRIVER="$PACKET/export-centered-moments.py"
python -B "$DRIVER" "${ARGS[@]}" --q4-lean > "$G/SDIRK8Q4CenteredMomentData.lean"
python -B "$DRIVER" "${ARGS[@]}" --other-lean > "$G/SDIRK8CenteredOtherMomentsData.lean"
for i in 0 1 2; do
  python -B "$DRIVER" "${ARGS[@]}" --fixed-gate "$i" > "$WORK/src/AuditSDIRK8CenteredMomentQ$i.lean"
done
replay_modules RKCert/ReviewedNative/PackedExprObservation \
  RKCert/ReviewedNative/SDIRK8Q4CenteredMomentData AuditSDIRK8Q4CenteredMoment \
  RKCert/ReviewedNative/SDIRK8CenteredOtherMomentsData AuditSDIRK8CenteredMomentCore \
  AuditSDIRK8CenteredMomentQ3 AuditSDIRK8CenteredMomentCross \
  AuditSDIRK8FixedCenteredMomentCircuit AuditSDIRK8CenteredMomentQ0 \
  AuditSDIRK8CenteredMomentQ1 AuditSDIRK8CenteredMomentQ2
~~~

The [receipt](CENTERED-MOMENTS-REPLAY.json) records strict compilation
and independent kernel replay on Lean 4.34.1 and 4.36.0. Generated
coefficient files and per-label gates remain untracked.
