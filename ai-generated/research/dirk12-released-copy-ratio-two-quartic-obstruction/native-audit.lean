module

public import RKCert.ReviewedNative.DIRK12MixedHankelCancellation

@[expose] public section

open RKResearch.Certified.DIRK12MixedHankelCancellation

example {R : Type*} [CommRing R] (a b c d x y z u v w : R) :
    J a b c d x y z * (6 * L a b u v) -
    J a b c d u v w * (6 * L a b x y) =
    6 * H a b c * theta a b c x y z u v w :=
  cross_factor a b c d x y z u v w

#print axioms hankel_cancellation
#print axioms cross_factor
