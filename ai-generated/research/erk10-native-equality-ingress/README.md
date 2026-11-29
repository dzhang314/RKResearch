# Native order-ten lower-bound ingress: physical equality, not an exclusion

[ERK10EqualityIngress.lean](../../lean/RKCert/ReviewedNative/ERK10EqualityIngress.lean) proves the entry to the written [fourteen-stage equality case](../ERK10-FOURTEEN-STAGE-EQUALITY.md) directly from the repository's reviewed rooted-tree order and a strictly lower matrix. The theorem is stated over characteristic-zero fields and therefore applies to real coefficients. It makes no assumption on output signs, zero output weights, or distinct clocks.

- Any strict ordinary order-ten tableau has at least fourteen physical stages. At width fourteen, the actual pure/numerical grade-five ranks are 5 and 11.
- The original reversed-coordinate dual vanishes at order one: transpose times the actual output equals the output times the reflected clock. Physical stage 14 is live at clock 1, its coordinate vector belongs to the genuine grade-five numerical room, and every grade-four pure vanishes there.
- Grade 5–8 numerical ranks are 11, 12, 13, 14. The reverse rooms at grades 0–3 have their exact dimensions and equal the actual complementary annihilators; the pair-credit and all-monomial constructors coincide there. The no-plateau argument uses the already-reviewed joint-invariant capacity theorem, not a claim of nonlinear order for a reversed matrix.
- Every pair of incoming rows is distinct, so in particular the physical second clock and its true quadratic deficit are nonzero.
- Cubic and quartic pure ranks obey the strict integer window 2 ≤ f3 < f4 ≤ 4. **If** f4 is 3 then f3 is 2 and the actual quartic pure room is exactly F3 + C F3. Uniform exclusion of f3=3 and visible low-grade pure directions is not established by this file.

It does not yet formalize the higher polynomial alias calibration, the stronger weighted-nine floor that pays the penultimate output, the cases with zero weights, or the real fourteen-stage exclusion. This module is a reusable native ingress to that work. Its dependencies use the repository's pinned Lean/Mathlib 4.36.0; it is not advertised as a stock-Lean-only module. Separate scalar receipts remain stock-portable.

Build the module with the project's reviewed RKResearch and Mathlib imports on the Lean search path, then check [the real landing and axiom audit](../../lean/AuditERK10EqualityIngress.lean). No additional certificate data, imported unchecked order result, or custom axioms are used.
