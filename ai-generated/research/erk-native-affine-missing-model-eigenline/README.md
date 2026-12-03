# A missing model coordinate forces an eigenline in the affine room

Over any field, consider two actual affine fits on the supporting
nodes, related by a rank-one clock commutator. At a missing model
node with nonzero commutator direction the scalar read vanishes.
On three distinct supporting model clocks the two fits then force
the first affine slope to vanish. In the linear-map formulation
an injective sampled inverse primitive makes the resulting
constant coefficient a nonzero eigenvalue.

This is a reusable linear-algebra leaf, not itself the Jacobi
classification, model-first-reveal comparison, or a tableau
exclusion. No characteristic-zero or real sign premise is used.

Replay the two files in the indicated order on Lean 4.36.0
with the repository-pinned Mathlib. Source and a different fresh
importer passed in 1.637 s and 0.901 s with no lint warning.
Both endpoints use only propext, Classical.choice and Quot.sound.
