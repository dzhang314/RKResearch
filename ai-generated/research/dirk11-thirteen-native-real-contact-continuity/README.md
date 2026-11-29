# Native contact continuity, exact cubic projection, and final real IVT

This advances the [native endpoint signs](../dirk11-thirteen-native-real-contact-signs/)
and the [real triangular route](../dirk11-thirteen-real-triangular-ingress/).
The strict endpoint tests and the continuity proof now refer to the
same explicit real arithmetic function, which is a literal Lean
polynomial evaluation.

* [DIRK11RealContactProjection.lean](../../lean/RKCert/ReviewedNative/DIRK11RealContactProjection.lean):
  the four cubic coefficients form `Gamma` and the contact is
  `Gamma.eval s`. The registered $\epsilon$ is the quotient of two
  cubic evaluations at $r$, so calibration gives `Gamma.eval r = 0`.
  The trace supplies the third root once the earlier roots are
  distinct and the cubic leader is live.
* [DIRK11RealContactSweep.lean](../../lean/RKCert/ReviewedNative/DIRK11RealContactSweep.lean):
  the same 495 gates are checked over the exact full $(z,a,p,r)$
  rectangle. All reciprocal operands are nonzero, so the contact
  is continuous under any continuous parametrization in the box.
  The calibrated denominator is positive, the cubic leader is
  negative, and $r>0>s$ throughout. These are exact kernel
  inequalities. [generate_sweep.py](generate_sweep.py) regenerates
  the source from the earlier endpoint generator.
* [DIRK11RealContactIVT.lean](../../lean/RKCert/ReviewedNative/DIRK11RealContactIVT.lean):
  the two refined rectangles are formally contained in the sweep.
  For continuous selected $a(z),p(z),r(z)$ staying inside the full
  box and meeting the fixed refined endpoint boxes,
  `exists_contact_of_selection` produces an interior parameter
  with all three cubic ghost roots.

The continuous selection for the initial three scalar equations
still has to be attached in Lean: check their full and refined
brackets, then use the
[compact-root selection](../../lean/RKCert/ReviewedNative/DIRK11RealRootSelection.lean).
The equality of the fixed-pivot four-sample outputs `barH` and
`barDelta` to the abstract quotient polynomials also needs native
matrix-elimination soundness. The real tableau assembly is
separate; no unconditional width-13 theorem is asserted here.

## Replay

    python3 -B ai-generated/research/dirk11-thirteen-native-real-contact-continuity/generate_sweep.py
    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RealContactIVT

The sweep checked in 16.5 seconds of wall time on pinned Lean
4.36.0. Source fingerprints are in [verified.txt](verified.txt).
