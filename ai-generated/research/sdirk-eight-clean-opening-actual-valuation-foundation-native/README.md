# Original SDIRK8 clean-opening valuation foundation

This packet is a small native Lean continuation of the actual clean-opening symmetric clock zero. It does **not** prove diagonal integrality, exclusion of the clean chart, or a new unrestricted stage bound. Its role in the proof is to locate the possible opposite openings at an oriented finite place and to supply the exact centered coefficients of the physical reciprocal clock.

## Statements proved

Work over any characteristic-zero field with an order-8 lower triangular Runge–Kutta tableau and a nine-edge `Frame A b g`, with common nonzero diagonal `g`. Write the two actual ordinary opening ratios as U = F.t/g and V = F.u/g. On the clean first-opening chart, `beta U = 0`, equivalently U² = 1+2U.

1. The exact reciprocal polynomial `archiveInfinityS` is the reverse of the actual symmetric tensor at diagonal cap 42, with opposite-degree cap 18. In particular, if xg=1 then
   its evaluation at V equals x^42 times the physical tensor value at (g,U+V,UV). The latter vanishes by the independently checked actual-S parent.
2. The clean quadratic chooses an injective coefficient embedding from Z[√2], with √2 mapped to U−1. A valuation subring of the original field can be chosen whose residue extends the finite field of characteristic 1031 with √2 mapped to 558, so U maps to 559. This requires no algebraicity or integrality of g or V.
3. If g does not belong to this chosen valuation subring, x=g⁻¹ is in it with residue zero. The normalized reciprocal clock has a unit leading coefficient in V at this residue, so V also belongs to the same valuation subring. Reducing its exact root gives precisely the alternatives V̄=0, V̄=1, or 2V̄=1. The theorem `actual_clean_oriented_infinity_centers` combines these conclusions directly for the original tableau. The nonintegral-diagonal condition is retained; no source-only defect, opposite-beta, or incidence hypothesis is needed.
4. The actual centered polynomial `archiveInfinityCenterPoly` for center c/D is the homogenized translate with inner coordinate Y=D V−c. Its supported outer slices r≤42 agree exactly with the independent literal centered tensor read over Z[√2]. The theorem `actual_center_mixed_transport` reads the coefficients after any coefficient-ring homomorphism. Thus the literal lower mixed vanishings and weighted boundary coefficients can now be used by a later valuation argument on the original polynomial, rather than on an unrelated modular model.

The proof uses integer cap reversal, coefficient reads and the original symmetric tensor; it does not reconstruct a dense bivariate projection. The import graph avoids the oversized old projective/nodal-gate branch and does not replace the original public historical locks.

## Reproducibility

The 21-declaration fresh axiom audit is in `AXIOMS.out`: 20 declarations have dependencies only among `propext`, `Classical.choice` and `Quot.sound`, and one is axiom-free. All fifteen accepted proof sources and this audit compiled cleanly with stock Lean 4.36.0, in separate reviewed serial groups using no increased heartbeat and with a 30-second / 3-GiB cap per source (total observed 66.865 seconds, maximum RSS 1,695,784 KiB). The expected exact result comprises 8,320 project artifact files.

The sixteen-entry `COMPILE-ORDER` rebuilds eight unchanged historical Git blobs at revision 2485ab5ea9f55e5a7365755b821ea9a8987ed56d and the eight local new or narrowly redirected sources. The old reader attempt exited zero but emitted two sequencing/unused-tactic lint warnings for the one line; its diagnostic, source and artifact-family hashes are retained in `REJECTED-READ-ATTEMPT.json`. That attempt is not accepted. Only the corrected reader (one `<;>` to `;` substitution) and its fresh warning-free family occur in `COMPILE-ORDER` and `NEW-ARTIFACTS`. No rejected family is copied into the result.

The replay verifies and reuses the public [actual original tensor zero](../sdirk-eight-clean-opening-actual-tensor-zero-native/README.md) and [literal centered coefficient](../sdirk-eight-clean-opening-clock-literal-centers-native/README.md) seals and their generic signed-radix parents. This avoids repeating 1,634 actual-S ancestor source records or copying the literal arithmetic table. Exact pinned historical blobs and parent manifests are required, rather than unconditionally using current HEAD versions of historical sources.

From the repository, use an independently checked actual-S result overlay and the independently checked literal/generic result overlay(s) (from the linked parent replays) as follows. Repeat the relevant overlay argument if the accepted byte families are held in more than one directory.

```sh
python3 -B replay.py --repo "$REPO" --lean "$LEAN" \
  --library-root "$MATHLIB_PACKAGES" \
  --actual-s-overlay "$ACTUAL_S_CHECKED" \
  --literal-overlay "$LITERAL_CHECKED" --verify-only
```

Then replace `--verify-only` with `--output "$FRESH_OUTPUT"` for a serial exact replay. The verification resolves the transitive actual-S source graph from its pinned replay, validates the additional fourteen literal/generic modules against their published source and artifact manifests, and checks the new graph and exact 63 directly used stock-family pins. Only the required 8,240 artifact files are symlinked into the fresh output. The accepted result is 80 new artifact files, with the exact expected 21-print output. If a parent seal has moved since its pinned publication, use a preserved copy of the research directory at the recorded parent revision as `--parent-root`. The theorem and artifact identities are byte-pinned.
