module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.TransportedMarkerBudget

theorem latestRepresentativeStrict {donor target representative : Nat}
    (strict : donor < target) (latest : target ≤ representative) :
    donor < representative :=
  Nat.lt_of_lt_of_le strict latest

theorem terminalRefund (r d : Nat)
    (hr : r ≤ 5) (hd : d ≤ 5-r) :
    (13-d)-1-1-(5-r-d) = 6+r := by omega

theorem commonRootDebit (r t reveals : Nat)
    (ht : t ≤ r) (h : reveals ≥ 6+r) :
    reveals-t > r+5-t := by omega

theorem headOnlyDebit (r reveals scalar : Nat)
    (h : reveals ≥ 6+r) (hs : scalar ≤ 4) :
    reveals-scalar ≥ r+2 := by omega

theorem zeroConstantHasNoScalarRead (f v a w : Int) (h : a=0) :
    f*a+v*w = v*w := by simp [h]

theorem zeroConstantOnNeutralPair (w : Int) :
    w*1+(-w)*1=0 := by omega

end RKCert.Research.ERK12.TransportedMarkerBudget
