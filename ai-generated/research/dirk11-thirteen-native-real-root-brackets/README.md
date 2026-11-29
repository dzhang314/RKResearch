# Native existence of the guarded real DIRK11 scalar tuple

This closes the root-selection part of the
[real triangular ingress](../dirk11-thirteen-real-triangular-ingress/)
in the Lean kernel. It uses the earlier
[signed contact and real IVT](../dirk11-thirteen-native-real-contact-continuity/).
It does not require a characteristic-zero irreducibility check or an
unproved continuous selection.

* [DIRK11RootBrackets.lean](../../lean/RKCert/ReviewedNative/DIRK11RootBrackets.lean)
  turns opposite endpoint signs and a live divided difference into
  a unique polynomial root on a closed exact real box. The divided
  difference is an explicit polynomial for all pairs in the box,
  so no derivative bounds or analytic implicit-function assumptions
  are used.
* [DIRK11RealRootBracketData.lean](../../lean/RKCert/ReviewedNative/DIRK11RealRootBracketData.lean)
  checks all 27 inequalities: the low/high signs and the divided
  difference on the full, refined-left and refined-right boxes for
  each of the initial three polynomials. It proves continuity of
  all three defining functions under their full-box guards.
  Every required arithmetic inequality has an integer
  `decide +kernel` proof.
* [DIRK11RealRootSelections.lean](../../lean/RKCert/ReviewedNative/DIRK11RealRootSelections.lean)
  obtains the nine exact bracket-existence/uniqueness theorems and
  exposes the three jointly continuous defining maps. The generated
  source can be reproduced by the two Python generators in this
  folder.
* [DIRK11RealProjectedTuple.lean](../../lean/RKCert/ReviewedNative/DIRK11RealProjectedTuple.lean)
  proves `exists_real_projected_tuple` without any existence
  assumptions: there is an interior $z$ and a guarded real
  $(a,p,r)$ such that the three actual prefix equations vanish
  and the last contact vanishes. The calibrated cubic has zero
  at $r$, its selected second root $s$, and its traced third root
  $\tau$. The endpoint refinements are transferred by uniqueness
  of each earlier root in its full box. The continuous parameter
  proof uses the compact closed-graph theorem.
* [DIRK11RealPrefixSources.lean](../../lean/RKCert/ReviewedNative/DIRK11RealPrefixSources.lean)
  identifies the arithmetic prefix with the Jacobi-pencil
  division by the fixed root and the next synthetic factor
  $Q=(X-a)S$. It also verifies the actual conditional cubic for
  $p$ and first-marker cubic $F=C(B+X-1)-(X-1)B^2$.

The final contact coefficients are the outputs of the **literal**
four-sample pivot program already used in the exact real replay.
What remains to prove in Lean is that this program solves the
abstract quotient equations as specified, and to connect the
weighted and ghost masses and the physical reverse rows to the
[native exact-order interface](../dirk11-thirteen-native-tied-ingress/).
This is an unconditional guarded scalar existence theorem, not
an unconditional real width-13 Lean tableau. It does not say that
the contact parameter has been shown in Lean to be a root of D360.

## Replay

    python3 -B ai-generated/research/dirk11-thirteen-native-real-root-brackets/generate.py
    python3 -B ai-generated/research/dirk11-thirteen-native-real-root-brackets/generate_selections.py
    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RealProjectedTuple
    lake build RKCert.ReviewedNative.DIRK11RealPrefixSources

The exact bracket module took 45 seconds on the pinned kernel.
The source fingerprints and printed axiom policy are in [verified.txt](verified.txt).
