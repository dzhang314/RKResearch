# Native regular-negative opening-axis projection

In the original all-dirty equal-opening nine-edge case, the previous
dispatcher reduces the problem to the regular negative component.
There the actual equations force E(g,u)=G(g,u)=N(g,u)=0, where N is
the literal cubic trace. This packet treats the first two equations.

The integer E/G cofactor identity is obtained from the degree-five
multiplication map in g. It is checked directly, coefficient by
coefficient, as a bivariate identity. The new generic checking rule can
omit absent coefficient products without changing either the packed
evaluation or its signed coefficient bound. There is no reliance on a
numerical Sylvester determinant in the Lean proof.

The verified identity forces the degree-293 integer opening polynomial
to vanish whenever E=G=0. That polynomial is exactly (u−2)^9 times the
degree-284 deflated polynomial. In the physical chart u≠2 is already
proved. The projection itself is valid in any field with the stated
scalar hypotheses. This does not conclude anything about N yet and
does not change an unrestricted stage bound.

## Reproduction

The 45 proof sources and fresh 9-declaration audit are pinned, with
six cofactor data/interface modules, 33 arithmetic rows and the
universal coefficient transport. All were checked on Lean 4.36.0.
The two generic packing lemmas use ordinary kernel-checked proofs.
With python-flint installed, replay.py --regenerate recreates the exact
E/G receipt and generated Lean data and compares their bytes. No
regular-negative E/N data or modular coefficient-field lift is needed
for this packet.
