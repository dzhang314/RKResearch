# Nonzero constant markers are excluded in the protected two/five full spread

**Theorem (written with exact arithmetic).** There is no real strict
nineteen-stage ordinary rooted ERK12 tableau with the actual flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5;r,q)=(4,5;2,5),
\]
and an original nonzero **constant** marker \(Q\) in the paid
head identity \(F(c)=e_{19}+U_0+wQ(c)\), \(F=XD_5\).
Here \(c=A\mathbf1,\ C=\operatorname{diag}(c),Y=I-C\);
\(r,q\) are the original forward and adjoint head lengths.
This is a complete constant-marker exclusion at the stated flags.
It does not exclude width nineteen in general; the real interval
remains **19–20**.

The [actual lower-core theorem](../erk12-nineteen-full-spread-r2-lower-core/README.md)
gives exactly the two-layer and three-layer cores in these flags.
A nonzero constant \(Q\) has no root, and hence cannot be
a shared root or an occupied active nonfixed pole.
This includes neutral and nonneutral original weights.
The dispatch is:

| Original core / chronology | Exclusion |
|---|---|
| Three-layer | [Complete nonzero no-shared-root three-layer proof](../erk12-nineteen-protected-two-five-three-layer-no-shared-complete/README.md). |
| Two-layer, last dirty at physical7 (u-first) | [u-first singleton proof](../erk12-nineteen-protected-two-five-u-first-singleton-no-shared-root/README.md). It explicitly allows constant \(Q\). |
| Two-layer, second clean at physical7 and last dirty at physical8 (q-first), either actual early scalar fit singular | [Both actual constant-marker singular exits](../erk12-nineteen-protected-two-five-q-first-constant-marker-singular/README.md). |
| Same q-first, both actual early fits regular | [Padded constant-marker projection and all small fibres](../erk12-nineteen-protected-two-five-q-first-constant-marker-projection/README.md), then [all three large-factor exits](../erk12-nineteen-protected-two-five-q-first-constant-marker-large/README.md). |

The two distinct singleton two-layer chronologies follow from the
original three-clean cut without identifying any dirty/clean peer.
In particular the actual original clean10 may have the numerical
clock of physical3 before its signed/marked equations are applied.
The regular proofs do not drop that possibility as an inlet assumption.
The scalar projections and the grade-seven detector use true
profiles of the unaltered original strict tableau, not a weighted
order assumption on a comparison method.

The separately established
[zero-marker exclusion](../erk12-nineteen-protected-two-five-zero-marker-complete/README.md)
is independent. This join adds no arithmetic or Lean assertion.
The two-layer q-first nonconstant no-shared case, all still open
shared fixed-root cases, and other width-nineteen rank flags are
not claimed here.
