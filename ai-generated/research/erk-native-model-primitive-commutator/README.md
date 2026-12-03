# The exact rank-one commutator of the doubly anchored model derivative

Over any field, interpolate samples divided by their squared distinct
clock and differentiate the doubly anchored interpolant. For a monic
nodal polynomial of degree equal to the number of samples, the marked
interpolant is its clock multiple minus exactly its highest coefficient
times the nodal polynomial. Evaluation at the original finite model
nodes gives the exact rank-one commutator with clock multiplication.
The commutator requires nonzero model clocks but not characteristic
zero; it does not relate these model nodes to physical RK stages.

Replay the two files in the indicated order on Lean 4.36.0 with
the pinned Mathlib. Both source and fresh audit passed warning-free
in 2.610 s and 0.978 s. Both printed endpoints use only
propext, Classical.choice, and Quot.sound.
