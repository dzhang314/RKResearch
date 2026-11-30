# Native fixed-degree projection of the mixed strict SDIRK7 contact

The previous [native Hermite deflation](../strict-sdirk7-native-hermite-deflation/README.md) puts both actual guarded mixed orientations on the same scalar pair \(Q(z,Z,H_s)=0,\ R_{\rm bare}(z,Z,H_s)=0\). This packet proves the degree-30 projection natively, provides a reusable finite coefficient resultant interface, and checks the exact joint finite reads separately.

## 1. Fixed degree and coefficient transfer

`SDIRKSevenCoefficientResultant.lean` defines ascending coefficient evaluation on `Fin (d+1)` and `Fin (e+1)`, and the fixed-size determinant of their shifted rows. These sizes are bounds, not a promise that either leading coefficient stays nonzero. On a common finite root \(s\), each shifted row evaluated against the powers \((1,s,\ldots,s^{d+e-1})\) is its shift times a zero polynomial value. The adjugate and first coordinate \(1\) force the determinant to vanish. This proof works over arbitrary commutative rings when the matrix size \(d+e\) is nonempty.

The file also proves the coefficient map identity. A nonzero determinant after a ring homomorphism to a residue ring certifies no common finite root after any **injective** coefficient extension. This does not reduce the putative root modulo a prime. Proving the residue determinant nonzero remains an explicit independent obligation; the generic lemma never silently assumes degree preservation, unit denominators, or a good reduction of the root.

## 2. The exact mixed cubic elimination

`SDIRKSevenCubicBezout.lean` gives a small exact formulation for two degree-at-most-three coefficient lists \(p_i,q_i\). With \(c_{ij}=p_iq_j-p_jq_i\), its \(3\times3\) matrix is
\[
 B=\begin{pmatrix}
 c_{10}&c_{20}&c_{30}\\
 c_{20}&c_{30}+c_{21}&c_{31}\\
 c_{30}&c_{31}&c_{32}
 \end{pmatrix}.
\]
The ordinary divided-difference coefficient identity is polynomial: multiplying by \(X-s\) gives \(p(X)q(s)-q(X)p(s)\). Descending from the highest coefficient proves \(B(1,s,s^2)^\top=0\) for any common finite \(s\), without dividing by \(s\) or by a leading coefficient. Thus \(\det B=0\). The same row equation gives the separate fraction-free read
\[
 \Delta(z)s=N(z),\qquad
 \Delta=B_{11}B_{22}-B_{12}B_{21},\qquad N=B_{12}B_{20}-B_{22}B_{10}.
\]
Every index is zero-based; \(\Delta\ne0\) is a separate hypothesis of the native division corollary.

`SDIRKSevenMixedProjection.lean` binds literal integer cubic lists \(p,q\) to \(5040Q\) and \(2R_{\rm bare}\) natively, and checks the exact field-independent polynomial identity
\[
 \det B(z)=-48z^4F_{30}(z)
\]
with a 31-entry ascending integer coefficient list retaining leading coefficient 11. The actual `actual_ZA_degree30_projection` and `actual_AZ_degree30_projection` obtain the fixed shifted determinant zero, \(F_{30}(z)=0\), and the fraction-free fiber read from the original `HasOrder 7` tableau. They keep precisely the phase and explicit arithmetic stride \(\ne1,2\) guards from the Hermite theorem. The actual \(z=\gamma^{-1}\) is nonzero. Neither an extra leading-degree guard, a minor guard, nor any ordinary order assumption on a reverse tableau appears in this projection.

## 3. Separate exact finite-fiber verification

`check-mixed-finite-fibers.py` reconstructs both mixed cubics independently from the beta model and the small Hermite form, then compares the conventional cubic Sylvester determinant to \(48z^4F_{30}\) with all coefficients. It separately compares the signed Bézout determinant. It checks exactly over \(\mathbb Q\) that \(F_{30}\) is irreducible and coprime to \(z\), both evaluated cubic leading coefficients, and the degree-24 fiber minor \(\Delta\). At prime 13, the factor degrees of \(F_{30}\) are \(6,12,12\); both relevant degrees 30 and 24 are preserved and the minor is coprime there as well. The characteristic-zero guard is checked by the exact polynomial Bézout identity, not by requiring any chosen root to have good reduction.

In \(\mathbb Q[z]/(F_{30})\) the script decodes \(s=N/\Delta\), represented by its degree-29 remainder, and substitutes this value into **both** cubics. Thus each \(F_{30}\) root gives one true joint scalar spacing, not an overlap of independent projections. The checks also certify the reconstructed \(s\) avoids \(0,1,2,2/3\), \(\kappa(s)=0\), and \(d(s)=0\). Exact real isolation finds 14 simple positive \(z\) roots, hence 14 real scalar pairs on the guarded spectral model. The optional `--intervals` flag prints the rational isolating intervals.

These finite guard, decoded existence, and real isolation claims are exact Python arithmetic, not native conclusions of the current Lean sources. They do not assert existence of a tableau on any fiber or close the remaining mixed physical constraints. The earlier [complete mathematical obstruction](../strict-sdirk7-eight-complete/README.md) is unchanged.

## Replay

On the same native pin as the Hermite packet and with its objects on LEAN_PATH:

```sh
lean -j1 -M3500 -o "$OBJ/SDIRKSevenCoefficientResultant.olean" SDIRKSevenCoefficientResultant.lean
lean -j1 -M3500 -o "$OBJ/SDIRKSevenCubicBezout.olean" SDIRKSevenCubicBezout.lean
lean -j1 -M3500 -o "$OBJ/SDIRKSevenMixedProjection.olean" SDIRKSevenMixedProjection.lean
python3 -B check-mixed-finite-fibers.py
sha256sum -c manifest.sha256
```

Tested on Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and one direct Lean thread, using only standard axioms. The exact SymPy replay takes about two seconds. The sources do not require the Mathlib resultant module or a broad additional dependency build.
