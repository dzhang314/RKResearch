# Actual real second-marker adapter with its live wedge guard

This checkpoint specializes the
[real four-site second-marker transfer](../dirk11-thirteen-native-second-mark-transfer/)
to the literal chart.

* [DIRK11RealSecondWedgeGuard.lean](../../lean/RKCert/ReviewedNative/DIRK11RealSecondWedgeGuard.lean)
  checks the exact strict sign of $U_F=1-\ell t_0+[X^2]L_2$
  over the entire swept parameter box. It is positive throughout,
  with a byte-replayable integer-interval proof.
* [DIRK11RealSecondMarkFromSquare.lean](../../lean/RKCert/ReviewedNative/DIRK11RealSecondMarkFromSquare.lean)
  proves the actual cubic-degree caps and combines the ordinary
  square once it is supplied, the named primitive product,
  the exact $\Gamma$ coupling, and the verified inverse of $P_g$.
  The first-root calibration eliminates the auxiliary coefficient.
  The traced second clock then gives $\mathcal H(s)=0$.
  Besides the chosen scalar tuple and four distinct ordinary sites,
  the square at those sites is its one missing algebraic premise.
  The multiplier's unit premise is the separately checked
  actual witness in the first module.

The [written ordinary-square proof](../dirk11-thirteen-weighted-first-second-ghost-zero-diagonal/)
is separate. The large symbolic identity is not claimed as a kernel
theorem in this packet. The literal physical tableau remains to be
assembled after the scalar proof.

    python3 -B ai-generated/research/dirk11-thirteen-native-second-square-adapter/generate_wedge_guard.py
    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RealSecondWedgeGuard
    lake build RKCert.ReviewedNative.DIRK11RealSecondMarkFromSquare

See [verified.txt](verified.txt) for the pinned axiom and source receipts.
