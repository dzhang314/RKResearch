module

public import Init

/-! Concrete finite determinant norms; no stage-count theorem is asserted by this module. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFifthProjectivePivots
def units (p : Nat) (v : List (Nat × Nat)) : Bool := v.all (fun t => (t.1*t.2)%p == 1)
theorem projectiveUnit0 : units 65537 [(37146,34988), (55062,30488)] = true := by decide
theorem projectiveUnit1 : units 65537 [(23634,24810), (39215,4524), (46568,50888), (48416,28154)] = true := by decide
theorem projectiveUnit2 : units 65537 [(15388,8667), (59002,45911), (52659,55995), (15673,35982), (63748,64438), (25333,32330)] = true := by decide
theorem projectiveUnit3 : units 786433 [(341232,442387)] = true := by decide
theorem projectiveUnit4 : units 786433 [(206453,2057), (175411,257785), (447723,18800)] = true := by decide
theorem projectiveUnit5 : units 786433 [(190960,197609), (234621,582810), (114350,366931), (744679,180721), (516913,451274), (633870,377966), (728319,142214), (308505,27475), (779183,444416), (287070,538378)] = true := by decide
end RKCert.Portable.SDIRK9ThirdFifthProjectivePivots
end
