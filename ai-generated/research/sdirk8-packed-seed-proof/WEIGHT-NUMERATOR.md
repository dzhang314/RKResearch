# The two reflected weight numerators share one readout

The [reflected nodal moment](NODAL-MOMENTS.md) also evaluates the
actual stored weight numerator after restoring its scalar denominator.
The [proof](src/AuditSDIRK8WeightNumRead.lean) gives both members of
each clock pair at once. With \(s\) the signed centered clock,
\(D\) the cleared clock scale, \(\lambda\) the stored scalar parameter,
and \(H\) the quartic moment sum from the earlier identity, the
normalized numerator factor is
\[
 \frac{s}{2D}\left(\lambda+\frac{H}{80640D^8}\right).
\]
The conversion uses the exact coefficient scales and holds over
characteristic-zero fields at a selector root. The earlier nodal
identity remains valid over commutative rings without these divisions.

The proof strictly compiled and replayed in the kernel on Lean
4.34.1 and 4.36.0. Use the same setup as the nodal certificate and
then run the existing replay function on AuditSDIRK8WeightNumRead.
The [receipt](WEIGHT-NUMERATOR-REPLAY.json) records the exact sources
and artifacts. The earlier certificate and its receipt are unchanged.
This step does not identify the legacy rational-list constructor,
prove nonvanishing, divide by the nodal derivative, or verify the
full tableau order.
