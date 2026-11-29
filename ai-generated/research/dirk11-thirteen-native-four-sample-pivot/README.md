# Exact native four-sample inversion for the real DIRK11 branch

This packet pays the ordinary quotient solve used in the
[guarded real scalar tuple](../dirk11-thirteen-native-real-root-brackets/).
The returned polynomial coefficients are those from the same contact
program, not a newly fitted solution or unchecked arithmetic.
Every theorem uses the standard Lean axioms.

* [DIRK11FourSamplePivot.lean](../../lean/RKCert/ReviewedNative/DIRK11FourSamplePivot.lean)
  verifies the leading row interchange and four Gauss--Jordan
  operations with the literal reset at each pivot column. The
  reset identity and preservation of previous unit columns give the
  final identity matrix without a matrix rank hypothesis.
* [DIRK11RealPivotIngress.lean](../../lean/RKCert/ReviewedNative/DIRK11RealPivotIngress.lean)
  identifies each of the four augmented matrix transitions with
  its emitted arithmetic coefficients. It checks all four pivot
  denominators on the *entire* real sweep using 184 exact enclosure
  gates and proves that the actual returned coefficients solve the
  original matrix. [generate.py](generate.py) reproduces the source.
* [DIRK11RealRemainderIngress.lean](../../lean/RKCert/ReviewedNative/DIRK11RealRemainderIngress.lean)
  gives seven explicit quotient/remainder witnesses, four for the
  multiplication matrix and three for the barred reads. In each case
  the arithmetic source literally has the form input = output +
  quotient times modulus. The three higher product inputs are
  also proved equal to the relevant source times the returned
  inverse polynomial. [generate_remainders.py](generate_remainders.py)
  reproduces the source.
* [DIRK11RealBarReads.lean](../../lean/RKCert/ReviewedNative/DIRK11RealBarReads.lean)
  combines the literal matrix solve and remainder identities to
  prove $P_g P_g^{-1}=1$ and the three required barred reads at every
  root of its actual modulus.
* [DIRK11RealBarSourceIdentities.lean](../../lean/RKCert/ReviewedNative/DIRK11RealBarSourceIdentities.lean)
  identifies the modulus with $(X-1)S$, the multiplier with $P+\kappa S$,
  and the three sources with $H_c=X J_4(zX)$,
  $\delta=I(XS)-I(X^2S)$, and $I(X^2P)$. In particular
  `gamma_coupling` proves the exact ordinary scalar identity
  $P_g\Gamma=\delta-\epsilon H_c$ at all four samples, and `pg_live`
  proves the ordinary denominator nonzero there from the same
  inverse. The source derivative $\delta'=(1-X)XS$ is also exact.

The last step completing the width-13 real tableau remains open in
Lean. It includes the other symbolic old sample identities, the
physical rescaling and support guards, and assembly of the sparse
reverse rows into the already checked native order interface. This
packet does not use an approximate equality at a selected root or
claim a new whole-tableau existence theorem.

## Replay

    python3 -B ai-generated/research/dirk11-thirteen-native-four-sample-pivot/generate.py
    python3 -B ai-generated/research/dirk11-thirteen-native-four-sample-pivot/generate_remainders.py
    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RealBarSourceIdentities

[verified.txt](verified.txt) records source fingerprints and the
pinned Lean/Mathlib versions.
