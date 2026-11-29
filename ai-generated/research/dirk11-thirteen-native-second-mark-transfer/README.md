# Native real second-marker source product and four-site transfer

This packet advances the
[ordinary reverse sources](../dirk11-thirteen-native-ordinary-samples/)
and the [literal second clock](../dirk11-thirteen-native-second-clock/).
The first proof uses the actual real polynomials and primitive
operators; it does not use a fitted tableau.

* [DIRK11RealSecondMarkProduct.lean](../../lean/RKCert/ReviewedNative/DIRK11RealSecondMarkProduct.lean)
  pays the anchored identities for $I(X^2P)$, $\delta$,
  and $\lambda I^2(XS)$ by differentiation, anchored evaluation
  or the previously checked first primitive difference. It
  defines the actual cubic $\mathcal H$ and proves
  $$B(1)\mathcal H P_g=B(r)\mathfrak F-(1-r)\lambda\delta+B(1)\nu H_c$$
  at the four ordinary sample sites. No width-13 matrix is an
  input.
* [DIRK11RealSecondMarkTransfer.lean](../../lean/RKCert/ReviewedNative/DIRK11RealSecondMarkTransfer.lean)
  proves that agreement of two degree-at-most-three real
  polynomials on four distinct samples makes them equal. Therefore
  the cubic-square span, once verified on all four samples,
  holds globally; the two known $\Gamma$ roots and the traced
  zero $D_L(s)$ then transfer the second marker using only the
  actual unit at the first root. It also proves
  $\mathcal H(r)=0$ for the actual real chart directly from the
  first calibrated surplus.

The ordinary squared-diagonal sample equality is still a separate
input to the second-marker transfer. It is already exact in the
[written proof](../dirk11-thirteen-weighted-first-second-ghost-zero-diagonal/),
but no kernel proof of that last symbolic identity or of the
physical width-13 tableau is asserted here.

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RealSecondMarkTransfer

Printed results use only standard Lean axioms. See [verified.txt](verified.txt).
