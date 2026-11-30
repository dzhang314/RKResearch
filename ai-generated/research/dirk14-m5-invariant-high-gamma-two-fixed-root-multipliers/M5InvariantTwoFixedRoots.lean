module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantTwoFixedRoots

open Lean.Grind

variable {R : Type} [CommRing R]

theorem excludedEndpointFactor (σ : R) :
    8*(σ-7)*(σ-6)*(σ-5)+48*(σ-6)*(σ-5)+72*(σ-5)+24
    = 8*(σ-4)*((σ-4)^2+2) := by
  grind only

theorem fixedDormantShape : (35*2^3-60*2^2+30*2-4 : Int)=96 := by decide

theorem proportionalMinor (p₀ p₁ r₀ r₁ u : R)
    (v₀ : p₀=u*r₀) (v₁ : p₁=u*r₁) :
    p₀*r₁-p₁*r₀=0 := by
  grind only
def short1237 : List (List Int) := [[155, 483, 1109, 139, 1070, 567, 1109], [559, 1097, 780, 233, 1070, 987, 602], [877, 916, 20, 990, 73, 437, 51], [567, 698, 1040, 523, 1233, 362, 693], [971, 892, 1049, 665, 150, 700, 442], [989, 454, 630, 90, 262, 268, 1003], [10, 107, 140, 73, 1070, 567, 562], [429, 729, 1029, 826, 1070, 987, 1149], [886, 819, 890, 944, 73, 437, 1227], [965, 388, 331, 506, 1233, 362, 1101], [167, 292, 42, 646, 150, 700, 473], [34, 422, 927, 540, 262, 268, 337], [165, 520, 909, 156, 1070, 567, 611], [988, 681, 943, 93, 1070, 987, 286], [526, 921, 190, 930, 73, 437, 110], [295, 698, 1041, 756, 1233, 362, 451], [1138, 1234, 437, 874, 150, 700, 566], [1023, 613, 1143, 1101, 262, 268, 810]]

def row (s : List Int) : Bool :=
  s.length==7 && s[0]?.getD 0 != 0 &&
  (s[1]?.getD 0 != 0 || s[2]?.getD 0 != 0 || s[3]?.getD 0 != 0) &&
  s[4]?.getD 0 != 0 && s[5]?.getD 0 != 0 && s[6]?.getD 0 != 0

theorem allShortGuards : short1237.length=18 ∧ short1237.all row=true := by
  decide

end RKResearch.DIRK14.M5InvariantTwoFixedRoots

#print axioms RKResearch.DIRK14.M5InvariantTwoFixedRoots.excludedEndpointFactor
#print axioms RKResearch.DIRK14.M5InvariantTwoFixedRoots.proportionalMinor
#print axioms RKResearch.DIRK14.M5InvariantTwoFixedRoots.allShortGuards
