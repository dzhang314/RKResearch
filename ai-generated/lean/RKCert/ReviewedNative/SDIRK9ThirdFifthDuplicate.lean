module

public import Init

/-! Concrete finite determinant norms; no stage-count theorem is asserted by this module. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFifthDuplicate
def units (p : Nat) (v : List (Nat × Nat)) : Bool := v.all (fun t => (t.1*t.2)%p == 1)
theorem pairAndAugment0 : units 65537 [(30365,64160), (20889,10253), (36714,40862), (9467,44139)] = true := by decide
theorem pairAndAugment1 : units 65537 [(57266,24096), (59967,45217), (51250,9945), (27698,17701), (57259,55902), (22684,61524), (2895,41586), (22222,2380)] = true := by decide
theorem pairAndAugment2 : units 65537 [(56608,35231), (2286,56793), (4417,27657), (10117,24778)] = true := by decide
theorem pairAndAugment3 : units 65537 [(1179,2557), (58031,19008), (1236,47456), (56131,12033), (38301,60082), (28348,26538)] = true := by decide
theorem pairAndAugment4 : units 786433 [(50020,416690), (252915,461129), (695533,47558), (668198,6698), (461130,432319), (517423,102633)] = true := by decide
theorem pairAndAugment5 : units 786433 [(186309,327787), (384546,248796), (219654,488668), (627784,206075), (183580,314706), (318005,99089)] = true := by decide
theorem pairAndAugment6 : units 786433 [(332623,552496), (63923,628797), (478435,346929), (175347,620380), (39909,474926), (587427,379646), (777771,229974), (67467,385529)] = true := by decide
theorem pairAndAugment7 : units 786433 [(593363,25894), (624742,72101), (285224,160844), (142723,112309), (528790,670716), (420131,613584)] = true := by decide
end RKCert.Portable.SDIRK9ThirdFifthDuplicate
end
