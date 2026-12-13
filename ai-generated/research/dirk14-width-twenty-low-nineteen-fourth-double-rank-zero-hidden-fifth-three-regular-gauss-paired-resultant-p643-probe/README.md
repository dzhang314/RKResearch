# Held p643 common-root probe for the single Gauss pair (69,101)

**Unrun source.** This is the single ordered-residue-pair probe of the
[pinned good-place ingress and paired-resultant design](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-paired-resultant-p643-ingress/README.md).
It concerns precisely the original regular two-clean DIRK14 Gauss
tie with split residue clean pair \((69,101)\) at a place over 643.
The other 41 pairs are untouched. A role is not excluded by this
unrun packet. The seven old split roots are used only as inputs;
no old zero-role result is imported.

## Fixed execution contract

Verify the source checksum and the five pinned proof/specialization
records through the linked ingress. Run \(\mathtt{probe.py}\) once
with standard-library Python, no arguments, one process, subject to
an external 15-second wall clock cap, no fallback prime or role.
There is no real-candidate reconstruction. All inputs are literal.
The seven known factors are multiplied back to the monic shifted
Legendre polynomial; this is not a root-finding step.

The probe constructs the two cleared polynomials in the same \(w,z\),
checks their bidegrees, and uses the exact degree-10/13 padded
quadratic remainder recurrence of the ingress. Each cleared
quadratic remainder is independently checked by exact polynomial
division. All three norm quotients are multiplied back, and the
three bounds \(48,61,65\) and the exact full \(R_2\) leader are
checked. Three fixed noncandidate \(w\)-specializations
\(2,3,4\) also compare both padded individual Sylvester determinants
and the joint determinant at the two fixed values \(\tau=1,2\).
The quadratic contraction uses a **single common \(z\)**, never
independent roots for the two determinants.

The ordinary joint gcd is checked by separate Euclidean quotient
and Bézout multiply-backs. Its **complete unsaturated** coefficients
are printed; only the quadratic-leader support is split for separate
reporting. At that leader's roots the finite \(z=-N/M\) is computed
and verified in the degree-three crop. The verified local ingress
excludes a genuinely projective \(z\), not a finite point with a
vanishing reduced denominator. Every other denominator zero is
retained and can only be annotated in the output.

For readability the one retained projection polynomial receives
exactly 643 Horner location reads, reporting base-field roots
together with the direct common \(z\) gcd and the \(z\) factors
on which any recorded guard vanishes. Its remaining non-base-field
cofactor is printed in full and retained, without further search.
This is a readout of one residue polynomial, not a second role
test or an enumeration of real candidates.

## Output and interpretation

Output is one JSON object with ascending coefficient order.
It includes the three polynomials, exact degrees and leader,
the unsaturated gcd, both Bézout records, proper/leader components,
the actual finite-\(z\) leader crop, and complete retained residue
support as ground rows and a remaining cofactor.
Intermediate norm numerators and Bézout verification products are
capped at degrees 119 and 130, respectively. All arithmetic is
exact in the one prime field. Any check failure aborts before
reporting a result.

A nontrivial unsaturated gcd bounds possible characteristic-zero
gcd degree by the ingress, not the number of distinct real roots
lifting a residue. Only an empty jointly admissible residue support
would exclude this specific ordered residue pair via the proved
integrality; any surviving denominator-drop case remains open.
No arithmetic has been carried out in preparing this held source.
