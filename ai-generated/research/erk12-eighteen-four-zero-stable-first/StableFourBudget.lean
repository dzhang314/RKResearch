module

public import Init

@[expose] public section

namespace RKResearch.ERK12StableFour

theorem interiorSeatDebit (interior endpoints living : Nat)
    (hi : 5 ≤ interior) (he : 2 ≤ endpoints)
    (hl : living = 14) (h : 3 * interior + endpoints ≤ living) : False := by omega

theorem rawMarksSpendAll (a b raw : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : raw = 4) (h : a + b ≤ raw) :
    a = 2 ∧ b = 2 := by omega

theorem onlyOneLivingForeign (livingMarks : Nat)
    (h : livingMarks ≤ 1) : 2 - livingMarks ≥ 1 := by omega

theorem twoLivingMasks (rawMask livingMask spare : Nat)
    (hr : rawMask ≥ 2) (hl : livingMask ≥ 2)
    (hsp : rawMask + livingMask + spare = 18)
    (h : rawMask + livingMask = 4) :
    rawMask = 2 ∧ livingMask = 2 ∧ spare = 14 := by omega

theorem mixedForeignSeats (headModel ordinaryModel foreign living : Nat)
    (hh : 4 ≤ headModel) (ho : 5 ≤ headModel + ordinaryModel)
    (hf : 3 ≤ foreign) (hl : living = 14)
    (h : 2 * headModel + ordinaryModel + foreign + 2 ≤ living) :
    headModel = 4 ∧ ordinaryModel = 1 ∧ foreign = 3 := by omega

theorem rawCarriedForeign (headModel foreign living : Nat)
    (hh : 5 ≤ headModel) (hf : 2 ≤ foreign) (hl : living = 14)
    (h : 2 * headModel + foreign + 2 ≤ living) :
    headModel = 5 ∧ foreign = 2 := by omega

end RKResearch.ERK12StableFour

#print axioms RKResearch.ERK12StableFour.interiorSeatDebit
#print axioms RKResearch.ERK12StableFour.rawMarksSpendAll
#print axioms RKResearch.ERK12StableFour.onlyOneLivingForeign
#print axioms RKResearch.ERK12StableFour.twoLivingMasks
#print axioms RKResearch.ERK12StableFour.mixedForeignSeats
#print axioms RKResearch.ERK12StableFour.rawCarriedForeign
