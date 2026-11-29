# The six direct residuals are actual physical adjoint equations

This packet checks the six defining donor residuals of the same chosen real seventeen-stage witness. The physical adjoint bank is ordered (q1,q2,q3,theta,q4). The captured zero-based (column, bank row, certified register) triples are:

- (12,1,790), (12,2,793): the two unpaid beta reads at donor U;
- (11,2,828): the third beta read at t;
- (10,3,904), (10,4,911): the lower two reads at d;
- (9,4,1028): the last read at b.

"DonorResidualCode.lean" stock-checks the exact rational-reference formulas on the actual strict A addresses. The literal lambda reference is formed when it is read; formal nominal earlier coordinates are not claimed to have separately materialized lambda registers. "DonorResidualPhysical.lean" converts the exact finite ranges into real matrix adjoint products: zero row tails are removed by support and earlier terms are removed only by strictness. It uses the previously verified actual clocks at all four chosen donor stages, so the lambda factor there is the actual physical theta times (c-u). The native root theorem supplies the six corresponding zeros, yielding the unconditional theorem "ERKPhysical.Donor.directResidualJoins".

The Stock 4.36.0 module checked axiom-free; the pinned real theorem reports only propext, Classical.choice, and Quot.sound. For replay compile "DonorResidualCode" after "ClockMeshCode", then "DonorResidualPhysical" after the real "NativeScalarPayout". The optional Python generator should be run in a disposable copy of the sibling source packets: the original "physical_gen.py" writes derived register tables as part of import. It never fits a new tableau.

These are precisely the direct residuals, **not** all entries of the five adjoint rows. The triangular solved entries, two late affine Schur repairs, the final column, and the first-eight actual supported closure are separate dependencies. The portable inhomogeneous solver and previously verified first-eight rank can be used in those later links. No native rooted order statement is implied by this packet alone.
