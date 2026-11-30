# Native finite-free residue-ideal lifting for polynomial obstructions

This module formalizes the characteristic-zero lift used in the [strict SDIRK7 width-eight lower proof](../strict-sdirk7-eight-complete/README.md#4-every-geometric-residue-fiber-and-the-lift). Its API is general; it takes a residue ideal certificate as a **Lean hypothesis**, not a Python boolean, and proves it forbids a common zero in a compatible characteristic-zero evaluation. It also plugs the actual pattern of quadratic-coefficient rank checks into that interface. The module does not claim a native `HasOrder` theorem.

## Theorems

Namespace `RKResearch.FiniteFreeResidueLift`:

- `compatible_of_basis_vectors`: take a base reduction \(\rho:R\to S\) and an algebra reduction \(A\to B\) commuting on scalars; the actual finite bases of \(A/R\) and \(B/S\) are compatible if their matching basis vectors reduce to one another.
- `scalar_in_ideal_of_residue_span_top`: if \(\rho\) is surjective, and a finite displayed list in \(A\) generates the unit ideal after reduction to \(B\), then its original ideal contains the image of a scalar \(d\in R\) with \(\rho(d)=1\). This result does not assume the residue algebra is reduced, or is a field, or that \(R\) is local.
- `not_common_zero_of_residue_span_top_injective`: an evaluation \(A\to K\) compatible with an injective scalar map cannot kill every generator. More generally `not_common_zero_of_residue_span_top` takes only the scalar nonvanishing implication at elements with residue one. Thus no good-reduction hypothesis on a hypothetical characteristic-zero solution is needed.
- `no_pencil_of_residue_span_top`: choose joint equations and a finite matrix of integral coefficients for quadratic equations in an affine parameter. If the residual joint equations and all three-row coefficient minors generate the unit ideal, then no compatible evaluation satisfies the joint equations and admits a common parameter for all those quadratics. The proof uses the vector \((1,t,t^2)\) without dividing by a selected slope or any power of \(t\).

The determinant proof is explicit: compatible coordinates lift a residue combination equal to one to some \(a\) in the original ideal. The multiplication matrix of \(a\) reduces to the identity, so its determinant \(d\) has residue one. Applying the adjugate to the coordinates of the algebra unit gives an actual element \(x\) with \(ax=d\cdot1\), proving ideal membership. This avoids needing any constructive choice of a good matrix minor. The lifted scalar certificate is stronger than just a statement of surjectivity after changing fields.

## Remaining composition to `HasOrder`

The [mathematical closure](../strict-sdirk7-eight-complete/DEPENDENCIES.md) still uses the following non-native interfaces; this module replaces only the final passage from a given residue ideal certificate to a characteristic-zero obstruction:

1. Literal tableaux: package the already native ranks and terminal reads with the remaining written physical chronology/ghost exclusions, weighted reversal, pivot-free cuts, and six-row Legendre rank into a single `HasOrder` implication on the actual eight physical indices. The older scalar Lean receipts are not this implication.
2. Projection arithmetic: instantiate the explicit integer \(Q,P_*,\mathfrak D,F,H\) in Lean, prove the two Hermite eliminations, the sharp degree-1818 projection, the four truncated local norm valuations and their exact specialized gcd exclusions. This gives the monic finite spectral equations used in the mathematical proof.
3. Actual finite algebra and certificate: instantiate \(R=\mathbb Z_{(101)}\), its residue map, the iterated monic extension on the four spectral variables, the compatible monomial bases and the joint ideal. Prove in Lean that the degree-1757 geometric factor inventory, joint fibers, guards and rank receipts indeed supply `Ideal.span ... = ⊤`. The current exact Python replay establishes those facts mathematically but is not imported as a Lean hypothesis or axiom. One can avoid forming a huge explicit multiplication matrix in this step by working fiberwise for the ideal certificate and applying the abstract theorem here.
4. Connect the actual cleared nine coefficient rows and selector equations to the evaluated tableau from step 1, then invoke `no_pencil_of_residue_span_top`; add the separate padding statement for smaller widths if desired. The real nine-stage existence proof is independent.

## Replay

Use Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the repository's pins at this frozen check. With those artifacts on `LEAN_PATH`, a direct, single-thread invocation is:

    lean -j1 -M3000 FiniteFreeResidueLift.lean

The file uses the module system and exports its public statements. There is no dependency on an existing RKResearch research namespace, no use of `native_decide`, and no change to the previously frozen mathematical lower packet. This is a matched Mathlib-native module, not a claim that it imports under stock Lean without Mathlib.
