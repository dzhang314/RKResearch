# Actual clean-opening first blowup and initial residue polynomial

This native continuation concerns the original order-eight nine-edge clean-opening chart of a lower triangular RK tableau with common nonzero diagonal, over a characteristic-zero field. It is **not** a diagonal-integrality theorem or exclusion of the remaining clean chart.

## What is proved

Let U=F.t/g and V=F.u/g be the two actual opening ratios, with beta(U)=0. The [oriented valuation foundation](../sdirk-eight-clean-opening-actual-valuation-foundation-native/README.md) supplies a valuation subring T of the original field whose residue extends F_1031 with U mapping to 559. Conditional on g not belonging to T, x=g⁻¹ is a nonzero element of T with residue zero, V is integral, and V reduces to 0, 1, or 1/2.

The three chart triples (c,D,m) are (0,1,12), (1,1,3), (1,2,3). For the actual centered reciprocal polynomial P(X,Y), with Y=DV−c, the prior literal certificate and physical transport supply exact (characteristic-zero) zeros of every mixed coefficient of total degree below m. The pure Y^m coefficient has nonzero residue, certified by the displayed inverse in F_1031. The generic weighted-center theorem uses the valuation property to force y/x to be integral: if nonzero small y had nonintegral y/x, put r=x/y in the residue-zero maximal ideal, substitute X=rY, factor Y^m from the resulting polynomial, cancel y^m, and reduce. The pure leading coefficient would vanish in residue, a contradiction. No root count, completeness, or discrete value group is used. The actual zero-y case has w=0.

Thus the same T contains an actual coordinate w satisfying DV−c=w x. The separate generic initial-form theorem substitutes Y=wX, factors the common symbolic X^m, cancels only the actual nonzero x^m, and reduces. For the actual chart, w's residue is a root of the exact boundary polynomial over F_1031. The following are its ascending coefficient lists:

| Center | Degree | Coefficients |
| --- | ---: | --- |
| 0 | 12 | 233, 961, 464, 215, 177, 629, 636, 351, 922, 450, 843, 317, 912 |
| 1 | 3 | 465, 355, 337, 912 |
| 1/2 | 3 | 663, 181, 634, 952 |

These are computed from the already checked exact Z[√2] boundary lists through the prescribed residue map, not independently assumed modular coefficients. They are not asserted root-free in the residue field or its algebraic extensions. The combined physical theorem `actual_clean_oriented_center_initial_roots` retains the conditional g∉T branch and all ordinary tableau premises; it requires no source-only defect, opposite-beta, incidence, or algebraicity premise. An additional physical incidence argument is needed to exclude nonintegral g.

## Native replay

The accepted five proof sources and the fresh seventeen-print audit were compiled with stock Lean 4.36.0, serially, default heartbeat and recursion settings, per-source 30-second/3-GiB cap. Total measured compiler time was 28.013 s and largest RSS 1,662,352 KiB. The seventeen audited declarations depend only on standard axioms. `REJECTED-ATTEMPTS.json` preserves the exact earlier error diagnostics and reconstruction patches for the two rejected weighted/selector drafts; those attempted families are not accepted.

The six-source delta uses the published valuation-foundation and its exact actual-S and literal parent seals. It contains only the new proof files, their exact artifact delta and audit; no ancestor tables or previous source bundles are recopied.

```sh
python3 -B replay.py --repo "$REPO" --lean "$LEAN" \
  --library-root "$MATHLIB_PACKAGES" \
  --actual-s-overlay "$ACTUAL_S_CHECKED" \
  --literal-overlay "$LITERAL_CHECKED" \
  --foundation-overlay "$FOUNDATION_CHECKED" --verify-only
```

Then replace `--verify-only` with `--output "$FRESH_OUTPUT"` to build the six sources in exact order. All input overlay arguments are repeatable. Parent seals must match their pinned publication manifests; use `--parent-root` to point to a preserved research directory if they have subsequently moved. Replay checks 8,315 exact foundation proof artifacts (the foundation's own audit module is not an input), 67 stock families, and 30 fresh artifacts, giving an expected 8,345-object result and exact seventeen-name standard-only axiom output.
