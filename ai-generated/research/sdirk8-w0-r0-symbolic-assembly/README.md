# Symbolic assembly of the first W=0 residual

The nine signed read identities assemble into three actual columns in
the jet quotient by $X^{33}$. Their scales are $2d,2d^6,2d^6$;
the determinant of the scaled columns is $8d^{13}$ times residual
zero. The conditional fit theorem cancels this mapped field unit if
the scaled integer determinant agrees with the original row-zero
target $X^3q_0$. It does not prove that agreement.

The denominator palette verifies all 120 source slots against 30
distinct powers of 13. It gives the common denominator $L=13^{30}$;
the remaining scale $S=8\cdot4^{13}\cdot13^{204}$ can stay outside
packing because $SL=8D^{13}$. The symbolic scale split does not
evaluate the determinant or expand the large power.

All four modules were built twice using stock Lean 4.36.0 with
byte-identical artifacts. The public axiom audits are in
`Audit.lean`; after building the imported modules, run it from
`ai-generated/lean` with `lake env lean`. To check pinned sources,
run `sha256sum -c ai-generated/research/sdirk8-w0-r0-symbolic-assembly/LEAN_INPUTS.sha256`
from the repository root. These are scoped assembly and exact
denominator results, not a residual equality or a stage exclusion.

A subsequent stock 4.36.0 dual build verifies the original target read:
the 30-slot tape for the numerator with common denominator is prefixed
by exactly three zeros, and the outer scalar acts on its evaluation.
The target bridge does not identify the evaluated tape with the
determinant. The target module passes all six public axiom checks.

The conditional endpoint is also verified in stock Lean 4.36.0.
It requires two independent hypotheses: the bare determinant agrees
with four residue tapes in the time quotient, and those tapes equal
the scalar multiples of the shifted target tapes. Both hypotheses
remain to be certified. The outer scalar is outside packing.

The cross-product pilot module proves the symbolic signed reduction
of the constant radical limb, and the time-carry identity in the
quotient. Its three axiom checks passed on stock Lean 4.36.0, with
two byte-identical builds. No concrete numeric limb is certified
by this module; the numeric comparison remains a premise.
