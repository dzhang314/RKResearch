module

public import RKCert.ReviewedNative.SDIRK9GradedRoleDischarge

public section
open RKResearch.Certified SDIRK9Graded

example {K : Type*} [Field K] [CharZero K] (q z : K)
    (hq : IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=0) (hz : z^3-6*z^2+3*z+4=0)
    (n k : Nat) (hn : 5≤n) (up : n≤9) (a : Fin (loCount k)) (t : Fin (hiCount (n+k)))
    (direction : Bool) (i : Fin 14) :
    IndexedBilinearReceipts.read (scalar q z) ((Role.dualJoin n k a t direction i).terms actualSymbols)=0 :=
  ((all_original_zero q z hq hz).back n hn up k a t).2 direction i

#print axioms RKResearch.Certified.SDIRK9Graded.all_original_zero
