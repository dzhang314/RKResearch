# Literal weighted adjoint and physical host ports

This packet proves two exact statements about the true raw forward matrix B,
the ordinary transpose of the chronological K whose eleven rows are checked
in WordAll. It uses the existing local residue and fixed-q decic/head
hypotheses; it assumes no rooted order condition of the matrix.

* For 0 <= j <= 4, B N_(j+1) is contained in N_j.
* For i > 0, 0 <= j <= 4 and i+j <= 8, the actual vector
  B(X^i) - (i+1)^(-1) X^(i+1) is in N_j.

Here X is the actual forward clock vector (componentwise powers), Y=1-X
is its reverse clock, and N_j consists of the true w-moment annihilator
through degree j and u-moment annihilator through degree j-2. The grade-four
kernel is exactly the joint kernel of the eight true K input columns, since
the two G/Z tail equations recover the last score and cofactor moments
using the unit 2-c/a+headN1. The leading principal minor is a unit, so the
three latest reverse entries determine a vector in that kernel.

The eight input column grades are 0,1,2,3,2,3,4,4. A grade-g input
has a score polynomial of degree <=g and a cofactor polynomial of degree
<=g-2. The corresponding output has the primitive score polynomial,
a cofactor polynomial of degree <=g-1, and only at grade four may have
a fixed degree-five Jacobi correction. This is checked for actual K,
including the normalizations of G and Z. Pair both forms against the
actual forward powers: cofactor terms have total degree <=7, the Jacobi
term uses forward degrees 1 through 4, and the rest cancel by the exact
beta pairing. For B N_(j+1) containment, every output form is paired
against its designated literal input kernel, with no quadrature assumption
on the test vector.

HostTail verifies the quadratic and cubic contacts at the final three
reverse slots, using the actual ports and strictness. The full host laws
then follow from grade-four membership of their residuals using the
tail-injection theorem. This packet is the standalone adjoint and port
proof. The actual tree-edge assembly and existence theorems are audited
separately.

After the baseline OrderAnn, WordD and WordAll, and the separate
FirstEdges/AdjointMoments packets, compile this topological order:
    for m in Ann4Words HostTail AdjointShape AdjointTailCoeff AdjointTailShape AdjointPair AdjointStep; do
      file=RKCert/ReviewedNative/ERK10FixedQ29Adic$m
      lean --threads=1 -o "$file.olean" "$file.lean" || exit
    done

Run from ai-generated/lean with the individual module objects and Mathlib's
dependencies on LEAN_PATH. The included standalone transcript is from
Lean 4.36.0 and contains only standard axioms.
