module

public import Init

/-! Arithmetic for the original degree cap, the two residual leading units and the cubic boundary separation. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdJointSecondClockCover
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
theorem originalCap : 12*210+60*(2+2+2+1+2)-780 = 2280 := by decide
theorem countedSupport : 464 + 24*3 = 536 := by decide
theorem leading65537 : (9339*36365)%65537 = 1 := by decide
theorem boundary65537_0 : (val [16995, 47572, 57119, 1] 0 65537 * val [13229, 33233] 0 65537 + val [57249, 49727, 17272] 0 65537 * val [24802, 52082, 9412] 0 65537)%65537 = 1 := by decide
theorem boundary65537_1 : (val [16995, 47572, 57119, 1] 1 65537 * val [13229, 33233] 1 65537 + val [57249, 49727, 17272] 1 65537 * val [24802, 52082, 9412] 1 65537)%65537 = 1 := by decide
theorem boundary65537_2 : (val [16995, 47572, 57119, 1] 2 65537 * val [13229, 33233] 2 65537 + val [57249, 49727, 17272] 2 65537 * val [24802, 52082, 9412] 2 65537)%65537 = 1 := by decide
theorem boundary65537_3 : (val [16995, 47572, 57119, 1] 3 65537 * val [13229, 33233] 3 65537 + val [57249, 49727, 17272] 3 65537 * val [24802, 52082, 9412] 3 65537)%65537 = 1 := by decide
theorem boundary65537_4 : (val [16995, 47572, 57119, 1] 4 65537 * val [13229, 33233] 4 65537 + val [57249, 49727, 17272] 4 65537 * val [24802, 52082, 9412] 4 65537)%65537 = 1 := by decide
theorem leading786433 : (604561*350983)%786433 = 1 := by decide
theorem boundary786433_0 : (val [550514, 630382, 602873, 1] 0 786433 * val [606049, 698129] 0 786433 + val [432152, 132124, 347024] 0 786433 * val [265776, 482542, 737918] 0 786433)%786433 = 1 := by decide
theorem boundary786433_1 : (val [550514, 630382, 602873, 1] 1 786433 * val [606049, 698129] 1 786433 + val [432152, 132124, 347024] 1 786433 * val [265776, 482542, 737918] 1 786433)%786433 = 1 := by decide
theorem boundary786433_2 : (val [550514, 630382, 602873, 1] 2 786433 * val [606049, 698129] 2 786433 + val [432152, 132124, 347024] 2 786433 * val [265776, 482542, 737918] 2 786433)%786433 = 1 := by decide
theorem boundary786433_3 : (val [550514, 630382, 602873, 1] 3 786433 * val [606049, 698129] 3 786433 + val [432152, 132124, 347024] 3 786433 * val [265776, 482542, 737918] 3 786433)%786433 = 1 := by decide
theorem boundary786433_4 : (val [550514, 630382, 602873, 1] 4 786433 * val [606049, 698129] 4 786433 + val [432152, 132124, 347024] 4 786433 * val [265776, 482542, 737918] 4 786433)%786433 = 1 := by decide
end RKCert.Portable.SDIRK9ThirdJointSecondClockCover
end
