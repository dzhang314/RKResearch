module
public import Init

@[expose] public section

namespace ERK12.FiveHeadZeroActive4Eight

structure P4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def pOne : P4 := ⟨1,0,0,0⟩

-- Direct reduction modulo the literal monic quartic in the old p.
def pMul (h u v : P4) : P4 :=
  let r6 := (u.d*v.d)%479
  let r5 := (u.c*v.d+u.d*v.c-h.d*r6)%479
  let r4 := (u.b*v.d+u.c*v.c+u.d*v.b-h.c*r6-h.d*r5)%479
  ⟨(u.a*v.a-h.a*r4)%479,
   (u.a*v.b+u.b*v.a-h.a*r5-h.b*r4)%479,
   (u.a*v.c+u.b*v.b+u.c*v.a-h.a*r6-h.b*r5-h.c*r4)%479,
   (u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a-h.b*r6-h.c*r5-h.d*r4)%479⟩

theorem grades : 3+1=4 ∧ 4+1=5 ∧ 5+1=6 := by decide

theorem beta64 : pMul ⟨22,314,231,457⟩ ⟨370,103,449,0⟩ ⟨267,47,334,37⟩ = pOne := by decide

theorem zero664 : pMul ⟨22,314,231,457⟩ ⟨305,392,430,463⟩ ⟨478,13,407,470⟩ = pOne := by decide

theorem zero764 : pMul ⟨22,314,231,457⟩ ⟨278,361,364,2⟩ ⟨124,361,353,66⟩ = pOne := by decide

theorem beta163 : pMul ⟨135,464,250,1⟩ ⟨186,90,464,0⟩ ⟨376,459,447,293⟩ = pOne := by decide

theorem zero6163 : pMul ⟨135,464,250,1⟩ ⟨154,45,69,195⟩ ⟨325,415,110,291⟩ = pOne := by decide

theorem zero7163 : pMul ⟨135,464,250,1⟩ ⟨317,107,257,128⟩ ⟨339,335,104,4⟩ = pOne := by decide

theorem beta240 : pMul ⟨421,339,63,285⟩ ⟨359,61,358,0⟩ ⟨42,384,363,434⟩ = pOne := by decide

theorem zero6240 : pMul ⟨421,339,63,285⟩ ⟨226,433,265,296⟩ ⟨317,364,70,61⟩ = pOne := by decide

theorem zero7240 : pMul ⟨421,339,63,285⟩ ⟨72,32,420,440⟩ ⟨258,38,231,403⟩ = pOne := by decide

theorem beta317 : pMul ⟨423,399,72,90⟩ ⟨31,47,34,0⟩ ⟨183,113,58,265⟩ = pOne := by decide

theorem zero6317 : pMul ⟨423,399,72,90⟩ ⟨265,53,424,68⟩ ⟨399,455,210,216⟩ = pOne := by decide

theorem zero7317 : pMul ⟨423,399,72,90⟩ ⟨426,3,371,400⟩ ⟨105,209,272,438⟩ = pOne := by decide

theorem beta416 : pMul ⟨335,265,440,113⟩ ⟨141,159,156,0⟩ ⟨241,376,447,406⟩ = pOne := by decide

theorem zero6416 : pMul ⟨335,265,440,113⟩ ⟨330,301,420,174⟩ ⟨17,136,246,236⟩ = pOne := by decide

theorem zero7416 : pMul ⟨335,265,440,113⟩ ⟨295,326,70,11⟩ ⟨160,316,138,48⟩ = pOne := by decide

end ERK12.FiveHeadZeroActive4Eight
