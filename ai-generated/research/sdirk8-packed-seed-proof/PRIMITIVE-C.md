# The grouped SDIRK8 nodal product

The existing [two centered factors](PRIMITIVE-ARMS.md) and
[orbital denominator readout](README.md#reading-the-first-five-cleared-nodal-factors)
combine into one exact grouped product. The cross factor uses the
same two already-checked square differences:
\[
 (v_7-v_m)-(v_7-v_a)=v_a-v_m .
\]
No new squared-clock evaluation is needed. The fixed factor is a
degree-six polynomial with a separate integer scale. A two-part
coefficient split replaces the final large square by three smaller
products; each multiplication still verifies both the integer packed
equality and the coefficient norm bound.

The [final theorem](src/CArmComplete.lean) is
PrimitiveC.eval_grouped_C_checked. It identifies the grouped packet
with the existing scaled orbital expression at a selector root over
any commutative ring, without cancelling any factor. It is not a
claim about nonvanishing, a selected real root, the stored reciprocal,
or order conditions. The independently checked arithmetic and the
pure product regrouping are separate in the source. Both Lean 4.34.1
and 4.36.0 passed the [recorded replay](PRIMITIVE-C-REPLAY.json).

## Replay

Use the [centered arm setup](PRIMITIVE-ARMS.md) to build the exact
A and M packets, and the original setup to build
AuditSDIRK8OrbitalEval for the same Lean pin. In the isolated workspace
from those instructions, generate the new integer data and closed
gate sources (Python with python-flint 0.9.0, without optimized mode):

~~~sh
G="$WORK/src/RKCert/ReviewedNative"
CARGS=("$DATA" "$G/SDIRK8PrimitiveAArmData.lean" \
       "$G/SDIRK8PrimitiveMArmData.lean")
python "$PACKET/export-primitive-c.py" "${CARGS[@]}" > \
  "$G/SDIRK8PrimitiveCData.lean"
for s in Cross A M Lo Mix Hi Sum; do
  g="CArmGate$s"
  python "$PACKET/export-primitive-c.py" "${CARGS[@]}" --gate "$g" > "$WORK/src/$g.lean"
done
replay_modules \
  RKCert/ReviewedNative/SDIRK8PrimitiveCData AuditSDIRK8PrimitiveCCircuit \
  CArmGateCross CArmGateA CArmGateM CArmGateLo CArmGateMix CArmGateHi CArmGateSum \
  AuditSDIRK8PrimitiveCReadout CArmComplete
~~~

The seven gates keep packed widths at or below 2,944. The exporter
authenticates and reuses the original arm files byte-for-byte. It
does not duplicate them or track new coefficient data. Follow the
source digests in the receipt for both authored and generated files.
