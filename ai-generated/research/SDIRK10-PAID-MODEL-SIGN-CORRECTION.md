# Correction of the normalized late-AP scalar model and restored exact receipts

The written three affected proofs already use the correct model. The old Python `late_ap_model` extracted its defect term with the opposite sign. Its old output receipts must not be used as proof of the affected nonvanishing tests; they remain reproducible only for historical provenance. The corrected replay modes restore the exact tests for the same hypotheses and conclusions, without changing the true stage identities, degrees, or rank proofs.

Let \(R_0=\Phi U,\ R_1=\Phi(XU),\ H=\Phi T,\ R=R_1-vR_0,\ \alpha=B(v)/\eta\), and set \(a=H+\alpha R_0,\ b=vH+\alpha R_1\). The actual affine multiplier is \(\ell=b-aX\). The physical null column is
\[
 F=-RT(X)\mathbf 1+\ell(X)(g-U(X)\mathbf 1).
\]
Its model is \(p=-RT-\ell U\), since \(g\) is a genuine zero-model column. It vanishes as required under the paid functional:
\[
 \Phi(\ell U)=bR_0-aR_1=-HR,\qquad \Phi p=-RH+HR=0.
\]
The former code formed \(p_{\rm old}=-RT+\ell U\), giving \(\Phi p_{\rm old}=-2RH\) instead. Changing the sign here leaves both true equations \(D=-\ell(w)\), \(D(g_5-U(w))=-T(w)R\) untouched. The corrected worker asserts the full coefficient identity \(\Phi p=0\) in the indeterminate \(v\) for every actual one- or two-strict frame; it does not test an assigned fourth value.

The same corrected model is used at every consumer of the actual kernel. In the genuine live row, \(d=\ell(a_{\rm live}),\,n=-p(a_{\rm live})\) and \(g_{\rm live}=n/d\); its strict error fit, numerator and explicit four-row determinant do not change. The live worker uses the linear-in-\(w\) term \(u_sV_s\), with \(u=\bar U_*\) the fourth grade input model and \(V_s=\mu((X-s)p)(s)\), not \(u_s^2\). The quotient/resultant, exact old factor exclusions, positive pool counts, and leading/coprimeness guards are unchanged. Scope is the three exact original theorem subcases below; no new unrestricted stage bound.

## AP restorations at the original split place

Corrected mode `--ap-paid-model-sign-corrected` independently reruns:
1. The all-five-dirty both-late two-outside AP theorem (original 9fb31d4fc, `SDIRK10-FIVE-GAUSS-BOTH-LATE-AP.md` first section). All 20/400/80 causal norms, 60 old-root retentions, and 160 live-dirty intersections pass at the original \(10079\) place.
2. The all-five-dirty both-late part of exactly two early among three distinct singleton outsiders (original 48d376474, `SDIRK10-FIVE-GAUSS-THREE-DISTINCT-TWO-EARLY.md`). All 80 retained degree-\((2,6)\) Sylvesters pass at the original \(10079\) place, with all graph and hull guards. The separate 20 clean-fourth, 20 clean-fifth and 20 both-clean checks retain the same original values.


## Independent regular mixed STAR restoration

Corrected mode `--regular-mixed-star-paid-model-sign-corrected` reruns the regular fourth mixed STAR packet (original b85d456e2, regular mixed STAR section of `SDIRK10-FIVE-GAUSS-THREE-DISTINCT-THREE-EARLY.md`). The accepted finite place for this updated receipt is \(10079\) with five simple checked Gaussian roots \(613,2326,5040,7754,9467\). All full degree-six anchor leaders, 160 old-label guards, 320 simple and 960 live norms, and both 80 each independent clean-fifth norms pass there. The former place \(2617\) has one zero simple norm with the corrected model; a separate split \(5113\) and the frozen \(10079\) both have none, so that finite collision gives no characteristic-zero obstruction. The analytic proof and scope are unchanged. Clean-fourth mixed STAR and both-initial STAR do not use this model and are not changed.


The earlier CLI flags reproduce the old outputs for historical provenance only. The corrected AP and STAR stdout SHA-256 values are respectively `594b94093a21420a3e8a4cacbb89091f19617af395f9ba5b140ae1f9bf09cf1e` and `61bdbecea6f783a1a10afa02d7cd56cfef08dcf24a232f8ed5dabc4c2290b69f`. Run both in the [shared verifier](sdirk10-five-gauss-width15.py) with Python assertions enabled. Both pass with empty stderr. This is exact arithmetic verification, not a Lean proof.
