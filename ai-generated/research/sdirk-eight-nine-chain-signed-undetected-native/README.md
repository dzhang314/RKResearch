# An undetected ordinary quadratic forces both accelerated heads to be live

**Theorem.** Let \(A,b\) be a lower triangular Runge–Kutta tableau over any characteristic-zero field with at most ten stages, common diagonal \(g\ne0\), and order at least eight. Assume its strict dependency graph has a nine-edge path ending at a nonzero output weight. If \(b_i(2Ac-c^2)_i=0\) at every original stage, both accelerated heads are nonzero at their fourth stages counted from their respective ends. The scalar three-hop coupling between the heads is then nonzero. Equivalently, the loss of either head forces \(b_i(2Ac-c^2)_i\ne0\) at some original stage.

The new direction is the signed one. The [ordinary direction](../sdirk-eight-nine-chain-ordinary-undetected-impossible-native/README.md) is imported for the final bilateral statement. The hypothesis is **pointwise**, not the scalar identity \(\sum b_i(2Ac-c^2)_i=0\); no ninth-edge exclusion follows. The written [nine-site square proof](../sdirk-eight-nine-chain-lost-nine-pooled-squares/README.md) of unconditional head detection is separate.

## 1. Recover the two silent rows without dividing by weights

Work in reversed physical order, using the reflected abscissae. If the signed head is lost, the [native original clock identities](../../lean/RKCert/ReviewedNative/SDIRK8NineCompleteLostClocks.lean) give the ten labels
\[
 g,\ g+t,\ g+2t,\ g+3t,\ a,\ m,\ 2m-a,\ 1-g-2u,\ 1-g-u,\ 1-g.
\]
One has either \(t=g,a=2g\), or \(t=2g,a=g\). In particular \(a\) is a duplicate of one of the first two labels. The location \(m\) is the literal abscissa read, with the undivided relation \(\operatorname{stamp}_1=mD\).

On the two *opposite ordinary* stages the true ordinary quadratic has entries \(g^2\) and \(\beta=g^2+2gu-u^2\). If \(\beta\ne0\), pointwise undetection thus forces the output weights of both original stages to vanish. The seven factors with roots \(g,g+t,g+2t,g+3t,1-g-2u,m,2m-a\) now vanish on all remaining live rows. Ordinary degree-seven quadrature on the reflected clocks gives zero for their scaled integral. If \(\beta=0\), the product of this scaled integral and \(\beta\) is automatically zero, so the resulting necessary equation is valid in both cases. No individual weight or clock difference was inverted.

## 2. Contradict that unlocalized identity in each of the two phases

Write \(u=gY,\ t=gx\), with \(x=1\) or \(2\). Multiply the seven-factor equation by \(D^2\), substitute the undivided middle relation, and remove only a power of \(g\) and a positive integer. The [archived original scalar certificate](../sdirk-eight-nine-chain-signed-undetected-seven-nodal/README.md) provides the complete univariate coefficient lists and cofactors. The native proof checks the three terms of the product of the two moving factors against five fixed factors. The contents are \(7168\) and \(3211264\). Twelve univariate coefficient equalities in each phase then express an integer polynomial in \(g\) as a combination of the unlocalized original cubic and this primitive nodal operand. A second integer identity makes that target incompatible with the independently proved degree-three-or-twelve diagonal alternative. There is no inference from nominal resultant degree, and no leading coefficient in \(Y\) or second-defect scalar is cancelled.

## 3. Return to the original tableau

The [endpoint](../../lean/RKCert/ReviewedNative/SDIRK8NineSignedUndetectedLoss.lean) invokes the original signed cubic and determinant, the original middle stamp and the signed nodal necessity in the same frame. [The prior coupling equivalence](../../lean/RKCert/ReviewedNative/SDIRK8NineDelayedPhysicalPencils.lean) uses all three actual consecutive nonzero taps. The last theorem constructs the frame from the original graph and order assumptions.

## Replay

From this directory in the canonical checkout:

~~~sh
python3 -B generate.py | cmp - generator-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
python3 -B ../sdirk-eight-nine-chain-signed-undetected-seven-nodal/certify.py \
  | cmp - ../sdirk-eight-nine-chain-signed-undetected-seven-nodal/original-exact.txt
python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" \
  --mathlib-path "$MATHLIB_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
~~~

The generator checks every regenerated Lean file against the archived bytes. The independent comparator checks the original signed order, the two homogeneous factors, both bivariate Bézout identities and both positive integer constants without taking a polynomial resultant. Only the original-witness regeneration needs python-flint. The native replay is Lean 4.36.0 with the pinned Mathlib, one process and a 30-second limit per source. Its importer prints the axioms of fourteen endpoints; ordinary Lean axioms are permitted, no custom axiom, admitted theorem, or native decision axiom. Only the previously documented warning from the unchanged upstream GradedProducts module is accepted.
