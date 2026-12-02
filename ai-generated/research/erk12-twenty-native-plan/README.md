# Native verification plan for the exact 20-stage order-12 method

This is a formalization plan for the published
[exact real 20-stage certificate](../erk12-f9-offmesh-interleaved-repeat-twelve),
not a new Lean theorem. The mathematical existence proof
and exact outward replays are already public. The desired
unconditional native endpoint is a strict real
\[
  A:\operatorname{Matrix}(\operatorname{Fin}20)(\operatorname{Fin}20)\mathbb R,
  \qquad b:\operatorname{Fin}20\to\mathbb R
\]
with reviewed RKResearch.HasOrder 12 and not HasOrder 13.
No use of small residuals as equality is planned.

## 1. Root existence by a six-to-eight padding adapter

The exact cubic-root-coordinate program in gates.py is
rational throughout. In particular its three literal cubic
roots are three actual input coordinates, not radical
subprograms. Record the six analytic outputs as a
rational register circuit; use six live variables and
pad both inputs and outputs by two extra equations
\(u_6=0,u_7=0\). This directly reuses the eight-coordinate
secant and closed-ball interfaces of
[the ERK11 native root packet](../erk11-seventeen-native-real-root)
and its
[trusted interval kernel](../erk11-seventeen-kernel-root-audit).
The padding means no changes to the proof of Jet.sec
are logically required. Parameterize only the source-data
generator and its concrete divisors/register counts.

Use dyadic centres as externally generated data, not
assumed semantics. A first target is at least 320 bits
and radius \(2^{-210}\); the exact decimal centre
can be rounded outward or proved inside the new box.
Recompute all bounds, signed reciprocals, and the complete
8 by 8 preconditioned two-point matrix norm. The two
dummy directions have identity preconditioner.
The concrete rational six-by-six block is justified by a
kernel-checked integer-scaled inverse or a certified norm
injectivity, as in the existing eight-coordinate route.
Use exact checked sharded Boolean certificates without
native_decide for theorem-bearing checks. The fast #eval
diagnostics, if any, are not used as assumptions.
Then the existing pinned Banach lemma gives an actual
zero of the padded circuit; expose the projection and all
nonzero guard intervals at that point. Distinguish a
literal root of the program from a root of the original
six named equations; the next adapter is necessary.

## 2. Bind register semantics to original scalar and paired gates

Define the polynomial, nodal and row algorithms over a
field independently of the emitted circuit: nd, polynomial
integration, cardinal division, true initial fourth and
fifth defects, first-six integral, and the Riesz Gram
evaluation. Unroll guarded sums/powers and polynomial
evaluation with chronological value lemmas linking each
named answer to its actual register. Check all root and
tail denominators, proof of norm, and distinct sites in
the same certified real box. Use the exact rational control
only for fixed coefficients and integer polynomial
identities, never to assert a variable equality.

The required actual nonlinear bridges are:
* Zero nodal integral and ordinary degree-eleven scalar
  quadrature, independent of the signs of the rule.
* Exact two receiving defect equations, the fixed old
  resonance, rank of the first five literal donor columns,
  and the one genuine extra sixth-receiver condition.
* The exact old trace on the true degree-five cofactor
  space, including the guarded polynomial divided
  difference identities that produced the scaled Riesz
  coefficients. In particular the affine zero does not
  meet \(t\).
* Degree-eleven pure Riesz moment transport and the
  correct independent penultimate causal read. This is the
  exact scalar/top bridge, not a numerical finite-tree check.

The [Jacobi-gates theorem](../erk12-f9-offmesh-interleaved-repeat-jacobi-gates)
provides the small identity inventory to turn into
native polynomial lemmas. Finite Jacobi Gram/nodal tables
are rational and good first portable leaf checks. Use a checked chronological Gaussian trace
for the genuine 3, 4, 5, 6, and 7 input solves, recording a
specific uniformly live pivot rather than a floating
pivot choice in the theorem path.

## 3. Certified actual words and the native physical glue

Define the 15 literal raw reverse slots and the first
seven nonconstant donor map. Give actual vectors on
Fin15 with explicit reads through length five plus the
two genuine size-six-source weighted payments. Prove the
top correction by the exact two-dimensional nullspace
argument and live 2 by 2 solve, or by the three new
original input witnesses in the published builder after
proving the structural identities. Do not present the
127/128 outward comparisons as proofs of equality.

Kernel-check the small rational F9 source using the fixed
literal rows at 0, midpoint and horizon and the exact
\(K_\rho\) two-source span. The
[existing 21-stage SourceBudget/PhysicalSource route](../erk12-twenty-one-native-order)
has reusable original-tree, signed-transpose and low
incoming-error interfaces. Its high cases are specific
to a different source bank. Add the simpler
nine-regular leading-pairing and full polynomial
telescope here rather than pretending their nonunary
and unary size-seven source assumptions coincide.

Use the reviewed RKResearch.Φ semantics on the full
raw Fin24 structure. Prove actual equality of the old
pairs under the signed normalized-column gauges.
The four same-row folds are an exact Fin24-to-Fin20
indexing map; sums of all outgoing coefficients and the
merged weights must bind to the actual tableau. The
[existing 21-stage literal fold proof](../erk12-twenty-one-native-fold-real)
is a useful native reindexing pattern, not a proof of
these new four merge addresses. Strict lower triangularity
is an independent structural result.

## 4. Rooted conclusion and exactness of the order

Reuse the generic reviewed elementary weight recurrence.
Expand the unique large child, with no product of two
large errors at order at most twelve. Prove exact
cancellation of the nominal terms by finite rational
polynomial integration, then discharge interior and bottom
pairs by degrees and the genuine \(H_6\) payments.
Handle the leaf and no-large-child cases explicitly.
This yields every actual reviewed root equality and
hence HasOrder 12; no 7,813 native residual tolerances
are needed for the proof.

For not HasOrder 13, evaluate the original size-thirteen
chain using the already bound physical tableau. A
separate signed real interval excludes zero after
subtracting its true factorial target. Keep the chain
address and the 20-stage theorem under distinct audit names.

## 5. Execution order and release boundary

Prioritize small portable constant checks and the offline
recorded gate circuit, then the one pinned root theorem,
then native word and fold bindings, and finally the
whole ordinary endpoint. Emit every actual Lean file with
module and correct public import/section visibility. Keep
ordinary Lean 4.34.1 onward leaf checks where the available
dependencies permit it; the native real high conclusion
targets the repository's pinned Mathlib revision.
Use a coordinated pinned compile window only. A frozen
release should include emitted source, generations,
exact hashes, reproducible builds, and #print axioms on
each final theorem. No generated executable, sorry,
arithmetic oracle or build product belongs in it.

The offline ingress record_gates.py already records the padded
root circuit and checks both dummy coordinates and the six
published rational-centre values independently. It contains
no generated Lean claim. Run it with Python 3, python-flint
and the canonical RK_RESEARCH_DIR to reproduce record.log;
an explicit --output path writes the compact JSON trace.
