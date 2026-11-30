# Actual mixed fourth reads and cardinal ingress for strict eight-stage SDIRK7

This packet fills the literal ordinary-order ingress left by
[the anchored all-distinct proof](../strict-sdirk7-native-mixed-distinct/README.md).
All ordinary order assumptions refer to the **original** lower triangular
tableau with nonzero common diagonal \(\gamma\). Neither orientation
assumes order of a reversed tableau. These are native joins to the
weighted fourth and cardinal data, not a native contradiction with the
finite all-distinct determinant.

## 1. Actual order moments and both literal banks

`SDIRKSevenAnchoredLiteralMoments.lean` defines
`uniformMean z`, with \(M_z(X^j)=z^j/(j+1)\), and
`literalModelClock rear z A`. The latter is the vector of original
scaled clocks \(zC\), or the actual scalar reflection \(z(1-C)\)
with physical indexes unchanged. No reordering is necessary to pay
the scalar moment identities. A later canonical reordering merely
relabels a finite sum.

- `actual_literal_uniform_power` pays the seven moments \(j=0,\ldots,6\)
  on either physical clock vector, from ordinary quadrature or the
  reviewed `reflected_power_mass`. It neither requires nonzero \(z\)
  nor distinctness, positivity, or nonzero individual weights.
- `actual_literal_seed_zero_power` pays the five zero moments
  of \(b_i a g_i\) for the true unscaled quadratic seed \(g_i\) and
  any common scale \(a\), via `probe_zeroSpace` and
  `reflectedProbe_zeroSpace`. Nothing is divided by an individual
  weight or seed.
- `actual_literal_cardinal_moments` combines these facts with
  the verified cardinal lemma. With true distinct labels \(x_i\),
  it supplies actual \(\lambda,p\) and all eight
  \(b_iD_i(x_i)=M_z(D_i)+\lambda\),
  \(p(x_i)=(b_i a g_i)D_i(x_i)\), with \(\deg p<3\).
  Here \(D_i\) is the product through the seven other physical sites.
- The four `actual_literal_{zero,arithmetic}_{front,rear}` theorems
  bind the actual clocks and seeds of either bank. A Z bank gives
  \(1,1+u,3-u\) and normalized \(1,t,t\), where
  \(t=(1+u)(3-u)-2\), without assuming \(t\ne0\) in that local read.
  An A bank gives \(1,1+v,1+2v\) in its own coordinate and reads
  \(H_v/H_v(1)\) with the genuine nonzero \(H_v(1)\).
  The rear seed interpretation uses the one visible weighted seed,
  which earns the needed third-from-last weight and the terminal
  normalizer. The middle weights are not presumed live.

## 2. Paid cubic models from reviewed monomial defects

`SDIRKSevenPaidFourthModel.lean` proves the genuine forward and rear
strict advances of the literal cleared quadratic words. It does not
enumerate rooted trees or assume a particular bank spacing to prove
the model. For a rear normalized clock \(y_i=z(1-C_i)\) and monomial
row \(w_j=(b_i y_i^j)_i\), put \(T=zA^\top-I\). Then the original
reviewed defect has the literal equality
\[
 T w_j-\left(\frac{w_{j+1}}{j+1}-w_j\right)
    =\frac{z^{j+1}}{j+1}\,D_{j+1},
\quad
 D_{j+1}=(j+1)A^\top\!\left(b(1-C)^j\right)-b(1-C)^{j+1}.
\]
The right side annihilates \(E_d\) when \(d+j+2\le7\).
A strict adjoint advance takes an \(E_{d+1}\)-annihilator to an
\(E_d\)-annihilator on the original tableau. Thus the first error is
paid against \(E_5\), the second against \(E_4\), and the third
against \(E_3\). The proof also checks the inherited grade loss
when transporting an earlier error, rather than assuming a
degree-three defect for the whole expression. In the primal
orientation the analogous statement is the reviewed
`monomialStageDefect_mem` followed by the actual forward maps on
the pure flag.

As a result the actual strict advance of the original front
quadratic word minus its degree-three model lies in \(F_3\);
the corresponding weighted reflected advance minus its model
lies in \(\operatorname{Ann}(E_3)\). The model is precisely
\(G=(J-I)H\) for the quadratic coefficients \(H\) of the literal
lift. The rear pairing is with the original tree columns, not
columns of a weighted transpose assumed to satisfy ordinary order.

## 3. Literal endpoint detector and weighted center joins

`SDIRKSevenLiteralFourthRead.lean` attaches these models to the
actual A-chronology. Let \(G=(J-I)H_v\) and let \(\ell\) be affine
with \(\ell(1)=-G(1)\),
\(\ell(1+v)=-G(1+v)/\kappa(v)\), \(\kappa(v)=1+2v-v^2\).
The normalized original seed, and its clock multiple, are ordinary
paid rows or columns in the same grade-three difference space.
The two **actual** endpoint sites identify the entire correction
by `cubic_head_unique` or `actual_reflected_last_two_unique`.
This proves full pointwise cubic-affine representations and then
the center cuts at original stage 3 (forward) and stage 4
(weighted rear), using zero-based indexing. The κ premise is
explicit in this local read, not concealed in an assumed clock
geometry. In particular the weighted rear center equation holds
even if its physical weight is zero.

`SDIRKSevenDistinctKappa.lean` earns κ for each actual distinct-label
chart. If it vanished, the paid first- or last-seed clock recurrence
would force the weighted row to be supported on one physical
endpoint. Its paid mass is zero. This contradicts visibility
in the front argument and the genuine nonzero terminal \(D_2\)
coordinate in the rear argument. The proof uses no assumption
on the mixed arithmetic span, and the rear result needs no
visibility premise.

`SDIRKSevenLiteralFourthCardinals.lean` composes these results.
For Z/A the canonical horizon clocks are original and the seam
uses the actual adjoint center at original stage 4.
For A/Z the canonical horizon clocks are reflected, but the seam
comes from the original forward center at stage 3.
The original arithmetic-endpoint scale \(\sigma\ne0\) converts each
side's normalized seed to the canonical Z seed normalization.
The two native theorems `actual_ZA_cardinal_fourth` and
`actual_AZ_cardinal_fourth` now give actual \(\lambda,p\), all literal
cardinal reads and the weighted equation
\[
 \ell(Y_c)\,p(x_c)+\sigma G(Y_c)
    \big[M_z(D_c)+\lambda\big]=0
\]
directly from original `HasOrder 7` and the chart guards. Neither
\(\ell(Y_c)\), \(b_c\), nor \(D_c(x_c)\) is canceled.
The same module identifies the cubic-affine cancellation on all three
actual arithmetic sites using the cleared advance and the proved local
seed profile, not a hypothetical interpolation read.

These local theorems do not require the mixed projection's exceptional
stride exclusions, do not prove those exceptions impossible, and do not
yet implement the final arithmetic closure. The remaining native joins
include the fixed-center guards and shifted-moment cardinal rewrite,
the polynomial anchor bookkeeping for \(D_s\), and the exact residue
determinant specialization in the prior anchored proof. Its exact
mathematical exclusion remains separate.

## Replay

Use pinned Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and one direct thread.
Build the completed dependencies of `SDIRKSevenActualTwoEndedPhases`
and `SDIRKSevenScalarCrossContacts`, the previous
`SDIRKSevenLiteralCardinals`, and reviewed
`RKCert.ReviewedNative.ReflectedPolynomialBudget`.
Then compile this packet's modules in this topological order:

1. `SDIRKSevenAnchoredLiteralMoments.lean`;
2. `SDIRKSevenPaidFourthModel.lean`;
3. `SDIRKSevenLiteralFourthRead.lean`;
4. `SDIRKSevenDistinctKappa.lean`;
5. `SDIRKSevenLiteralFourthCardinals.lean`.

From a source directory use `lean -j1 -M3500 -o "$OUT/Module.olean" Module.lean`
with the dependencies on `LEAN_PATH`, no broad build. No stock-only
portability claim. Only the usual Lean logical axioms are used in the
checked endpoints.
