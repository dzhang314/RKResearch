module

public import Init

@[expose] public section

namespace DIRK13PublishedField

theorem radicalDiscriminant :
    (44209625600 : Int)^2 - 4*22702080000*199463751 =
       244691200^2 * 32341 := by decide

theorem nonsquareIntegerBounds : 179^2 < (32341 : Nat) ∧ 32341 < 180^2 := by decide

theorem modularInput :
    (22702080000 : Int) % 61 = 55 ∧ 44209625600 % 61 = 40 ∧ 199463751 % 61 = 34 ∧
    (59*15619359988050 - 19331042761861 : Int) % 61 = 0 ∧
    (23*104129066587 - 639723378496 : Int) % 61 = 0 ∧
    (48*371889523525 + 589862855667 : Int) % 61 = 0 ∧
    (37*14875580941 + 100172076672 : Int) % 61 = 0 := by decide

theorem unitDenominators :
    ([22702080000,15619359988050,104129066587,371889523525,14875580941] : List Nat).all
      (fun n => n % 61 != 0) = true := by decide

theorem quadraticResidueTests :
    ((27^2 + 4*26 : Nat) % 61) = 40 ∧
    (40 : Nat)^30 % 61 = 60 ∧ (31 : Nat)^30 % 61 = 60 := by decide

theorem reducedDiscriminant :
    (59^2 + 26*23^2 - 4*48 : Nat) % 61 = 24 ∧
    (2*59*23 + 27*23^2 - 4*37 : Nat) % 61 = 13 ∧
    (24^2 + 27*24*13 - 26*13^2 : Int) % 61 = 31 := by decide

end DIRK13PublishedField
