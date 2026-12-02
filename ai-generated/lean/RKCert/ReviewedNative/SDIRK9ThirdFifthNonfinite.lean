module

public import Init

/-! Concrete finite determinant norms; no stage-count theorem is asserted by this module. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFifthNonfinite
def units (p : Nat) (v : List (Nat × Nat)) : Bool := v.all (fun t => (t.1*t.2)%p == 1)
theorem finiteMate0 : units 65537 [(51495,48441), (48808,7604)] = true := by decide
theorem finiteMate1 : units 65537 [(61495,12274), (33171,28820)] = true := by decide
theorem finiteMate2 : units 786433 [(285653,625335), (771022,581494), (677680,618376)] = true := by decide
theorem finiteMate3 : units 786433 [(401288,88031), (711377,348549), (438940,140436), (267610,272664)] = true := by decide
end RKCert.Portable.SDIRK9ThirdFifthNonfinite
end
