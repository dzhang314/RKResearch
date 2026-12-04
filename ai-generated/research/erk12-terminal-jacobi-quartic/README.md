# Terminal-zero Jacobi geometry for the exterior F5 construction

These are scoped results in the 19-stage exterior F5 construction for order 12. The corrected terminal condition and its Jacobi trace are necessary in the stated rank-four chart; the cubic numerator and matching the seven-node Lobatto functional through degree 12 are sufficient choices for a subfamily, not necessary conditions. The fixed cubic mesh has a nonzero control-invariant mixed error. A different quartic mesh makes all 180 specified double-error products zero, but does not satisfy all the corresponding full rooted conditions.

The two last-control replays are separate tableaux. The first-order-11 repair pays 1,570 of the 1,842 size-eleven trees. The other pays 99 full mixed size-twelve rooted conditions. Both have exact order ten, passing all 1,205 original conditions through ten and failing a named size-eleven condition. Neither proves that the same tableau has the other's extra properties or that the real ERK12 interval changes.

Run any of the five standalone Python scripts from this directory. Independent replay used Python 3.12.16, mpmath 1.3.0, and SymPy 1.14.0. The sealed source hashes and matching independent stdout outputs are included. No Lean-native claim is made.
