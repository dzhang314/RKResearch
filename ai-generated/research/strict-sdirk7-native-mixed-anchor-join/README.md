# Native original-tableau closure of the all-distinct mixed anchor, with one explicit finite premise

This is the native continuation of
[the exact one-determinant all-distinct exclusion](../strict-sdirk7-native-mixed-distinct/README.md)
and [the actual fourth/cardinal ingress](../strict-sdirk7-native-mixed-literal/README.md).
It completes the native *tableau-to-obstruction* chain in both mixed
orientations. The actual arithmetic specialization to the three
finite unit values is a separate premise, not an axiom supplied by
the Lean modules.

The endpoints are `no_actual_ZA_of_anchor_certificate` and
`no_actual_AZ_of_anchor_certificate`. They start from ordinary order
at least seven for the original strict eight-stage tableau, its
actual two tap phases, a visible weighted quadratic seed, eight
distinct literal clocks, and the explicitly nonexceptional arithmetic
stride \(v\ne1,2\). No result here asserts ordinary order of a reversed
tableau or treats the exceptional strides.

## 1. Actual center reads and shifted moments

`SDIRKSevenAnchoredCenterMoments.lean` builds the canonical
`ScalarCrossContacts` in the actual two orientations. In A/Z it uses
the already reviewed scalar \(\beta\) reflection and proves
`ScalarCrossContacts.scalarMirror`. This sends the original centers
\((a,c)\) to \((z-c,z-a)\); no reflected order predicate is introduced.
The physical center identities become
\[
 a=zL/T,\qquad c=zM/T
\]
once the explicitly retained finite guard \(T\ne0\) is available. The
proof uses both actual linear contacts without inventing intermediate
center weights.

Uniform reflected monomials use the exact normalized mean
\(M_z(X^i(z-X)^j)=z^{i+j}i!j!/(i+j+1)!\), proved by binomial expansion
and a small exact bounded scalar check for \(i\le4,\ j\le3\).
This identifies the two actual paid crossing equations with
\[
 \Psi(G(z-X))=0,\qquad
 \Psi((X-c)H_v(z-X))=0,\qquad
 \Psi(f)=M_z[(X-a)P_2(X)f(X)] ,
\]
where \(P_2=X^2-4X+2=2H_Z\). In the second equation dividing the A
profile by \(H_v(1)\) is a scalar operation; its nonzero physical
normalizer was earned in the preceding packet. All mean degrees are
at most six. The only role of the fixed-site rule is to evaluate the
two \(\Psi\) inputs, which have degree at most three.

## 2. True cardinal bookkeeping and no synthetic sites

`SDIRKSevenLiteralAnchorPolys.lean` uses the literal canonical vector
\[
 1,\ 1+u,\ 3-u,\ a,\ c,\ r_0,\ r_1,\ r_2
\]
and the four-site vector \((c,r_0,r_1,r_2)\). Set
\(t=(1+u)(3-u)-2\). Multiplying out the head pair gives the actual
factor \(P_2+t\); the nodal polynomials are proved by exact
factorization and cancellation of the monic linear factor, not by a
claim about the roots of a hypothetical \(s=2\) tableau.

Let \(W_0\) be the anchor origin cardinal mean and \(B,d\) the two
fixed nodal means of the prior proof. The real origin cardinal read
is \(W_0+tB\); the two true head-pair reads are
\(W_0+B+d(x_i-1)\). A fixed read is \(W_0+A_q+tV_q\), with
\[
 A_q=(q-1)\Psi\!\left[\Pi(X)/(X-q)\right]
    =(q-1)\Pi'(q)\,\omega_q .
\]
Here \(\Pi\) is the monic product through the four true fixed sites
and \(\omega_q\) is the true cardinal coefficient for \(\Psi\)
at those sites. Both equalities and the explicit center and three
rear derivative factors are native. This calculation never adjoins,
isolates, or tests roots of \(P_2\).

`SDIRKSevenAnchoredCardinalJoin.lean` uses the genuine eight-stage
quadratic seed numerator \(p\) and the true free moment \(\lambda\).
Since \(\eta=(\lambda+W_0)/t\), the actual head reads cancel to
\(p=t[B+d(X-1)-\eta P_2(X)]\). There is no \(s-3\) division. The paid
four-site moments and true fourth-read seam give the affine slope
equation used by the preceding native quadratic exclusion. The
native `no_literal_anchor_of_finite` theorem now takes exactly the
two-unit finite gate for the slope and one rear-sample determinant.

## 3. End-to-end native interfaces and the finite gate

`SDIRKSevenActualAnchorGate.lean` proves the two endpoints above.
Z/A uses the original cardinal ordering. A/Z uses scalar reflection
and the actual finite permutation `Fin.revPerm`. Its cardinal
reindexing is proved on the full nodal product and by cancellation
of the true linear factor. The original forward fourth cut supplies
its center; the argument never reassigns ordinary order to the
permuted method. The literal A-site zero reads and the necessary
nonzero \(t\) come from the verified original guards.

The **one remaining native premise** is `AtomicMixedCertificate K`:
at a true root \(F_{30}(z)=0\), with the native exact
\(v=N(z)/\Delta(z)\), the following three values are nonzero:
\[
 T(z,v),\quad
 \alpha(z,v,a(z,v),c(z,v)),\quad
 \det[U,S_\eta,f_\eta] .
\]
They are exposed literally as `anchorGateValues` in
`SDIRKSevenSpectralGateTapes.lean`. That module connects three
certified residue unit tapes to `SpectralAnchorGate` and thus to
both original-tableau theorems. The previous exact Python replay
`check-anchored-distinct.py` already checks this same mathematical
gate at both primes 13 and 23, including intermediate inverses.
There is no claim that the Python receipt is a native Lean proof.

`SDIRKSevenFiniteFractionBridge.lean` proves the reusable finite-free
transfer for arithmetic circuits with divisions. A joint fraction
carries an integral numerator and a denominator with unit residue,
and simultaneously represents the value in the exact evaluation
and the value in the residue algebra. A residue inverse must
provide and verify the product-one identity. This first proves the
true exact denominator nonzero via the compatible finite-free
multiplication determinant, and only then invokes the exact inverse.
The final residue unit lifts in the same way. Crucially, the exact
candidate never needs a residue point or good reduction.

For a concrete future tape, one can use the monic integral horizon
polynomial \(\widehat F(Y)=11^{29}F_{30}(Y/11)\) at \(Y=11z\).
Its standard basis has length 30; both 13 and 23 preserve the
normalization. Still to certify natively are the concrete compatible
quotient basis and the checked scalar arithmetic tape for the three
literal expressions. As a first small subcertificate, the cleared
center numerator \(720\,\Delta^3 T(z,N/\Delta)\) has degree 75,
pseudo-remainder degree 29, and preserved leading degrees and
coprimality modulo 13. Run `python3 -B check-center-pilot.py` with the adjacent projection packet
to verify the exact pseudo-division and residue Bézout identity. This is
not yet a Lean theorem.

## Replay

Use pinned Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Compile the already frozen `FiniteFreeResidueLift`,
`SDIRKSevenAnchoredLiteralMoments`, `SDIRKSevenAnchoredRearSamples`,
`SDIRKSevenLiteralFourthCardinals`, `SDIRKSevenExactCrossContacts`,
and `SDIRKSevenMixedMinorGuard` dependency chains first.
Then compile `SDIRKSevenAnchoredCenterMoments`,
`SDIRKSevenLiteralAnchorPolys`, `SDIRKSevenAnchoredCardinalJoin`,
`SDIRKSevenActualAnchorGate`, `SDIRKSevenFiniteFractionBridge`
and `SDIRKSevenSpectralGateTapes` in that order. Use one direct
thread, e.g. `lean -j1 -M3500 -o "$OUT/Module.olean" Module.lean`
with `LEAN_PATH` including the pinned dependency libraries.
No stock-only-portability claim.
