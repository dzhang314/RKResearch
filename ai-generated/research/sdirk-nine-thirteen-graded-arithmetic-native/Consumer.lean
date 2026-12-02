module

public import RKCert.ReviewedNative.SDIRK9GradedAllArithmetic

public section

open RKResearch.Certified

example {K : Type*} [Field K] [CharZero K] (q z : K)
    (hq : IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=0)
    (hz : z^3-6*z^2+3*z+4=0) (i : Fin 553) :
    IndexedBilinearReceipts.read (fun k=>(SDIRK9Graded.basis k).value q z)
      (SDIRK9Graded.canonical i)=0 :=
  SDIRK9Graded.every_canonical_vanish q z hq hz i

#print axioms RKResearch.Certified.SDIRK9Graded.all_good
#print axioms RKResearch.Certified.SDIRK9Graded.canonical_indexed
#print axioms RKResearch.Certified.SDIRK9Graded.every_canonical_vanish
