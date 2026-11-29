# Native fifth-gap calibration from four actual signed physical observations

This strengthens the [fifth determinant gate](../dirk13-vertical-fourth-gate-native/README.md):
the identity in that gate took the four scaled entries as input;
`true_fifth_table` now derives ALL FOUR for EVERY query label z. There
is no assumption that any tabulated scalar or head gap equals its
computed expression. The 17-stage integer bound itself is unchanged.

The available observations are the first scalar at 1 with ratio 1/2,
the second at t with ratio g, the genuine vertical at u, and the proper
fourth scalar at x with ratio G. Individual row scales need not be
positive or normalized; each of their head components is nonzero.
The first three physical indices precede the fourth. The two
[forced ratios](../dirk13-vertical-amplitude-native/README.md) and
θ(x)=0, including both exceptional discriminant roots, are input as
the already derived predecessor identities. The two physically paid
null features are the scalar three-site hull S3=(Y−1)(Y−t)(Y−x)
and the mixed pair (−p₂,Y−u), with p₂ the quadratic interpolant of
the three actual (Y−u)h/v samples.

* `p_from_copies` interpolates p₂ natively. With B=3t−1, D=t²−6t+1
  and U=u−1, its three coefficients times 2BD are respectively
  4U t²(t+1), −8Ut(t−1)², U(t−1)²(t+1).
* `scalar_calibration` derives both scalar gaps from these coefficients
  and the literal formal monomial integrals of M and YM. These ordinary
  primitives are the semantic assumptions, not interpolated gap values.
* The two signed gap functions have known degree at most three.
  `fit_head` uses their true finite-matrix equations (the two paid
  reads M,Q and YM,YQ and strictly previous physical zero inputs).
  At the four observations they therefore have four fixed samples,
  needing no new tap calculation, even at the head-only third row.
  The proposed cubic coefficients match by the two short integer
  divided differences in PivotCoeffs.lean and the two forced ratios.
  Four-point interpolation now identifies the full functions.
* `true_fifth_table` assembles these results. Composing it with
  `proper_fifth_cannot_be_fresh`, `unseen_zero_cannot_carry_head`,
  `simple_old_cannot_split` and `old_vertical_cannot_split` produces
  the earlier proper/fifth exclusions without a tabulated interpolation
  premise. The hypotheses still explicitly distinguish paid mixed
  finite-row reads, their correction-degree bounds, prior null inputs
  and their ordinary polynomial primitives from a full order assumption.

Four stock Lean release kernels checked the complete implication;
there is no full end-to-end unrestricted tableau theorem in this packet.
After building the preceding native normalization, signed chronology,
third/fourth calibration, uniform amplitude and fourth/fifth gates in
a version-specific directory D, set LEAN_PATH=D, compile PivotCoeffs
into D, then check FifthCalibration.lean with `-j 1`.
`derive-pivot.py` checks the small coefficient file from the existing
physical rational-function prefix over Q; the Lean file then proves
both divided-difference identities symbolically. The default script
mode does not write. Its independent physical source is not treated
as a proof of the new Lean theorem.
