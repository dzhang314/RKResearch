module

public import CardCode

@[expose] public section

namespace ERKPhysical.FinalQuadratic
open Cards
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def gIds : List Nat := [106,107,108,109,110,111]
def sourceIds : List Nat := [1304,8,0,1,2,9,5,3]
def puNodes : List Nat := sourceIds.take 7 ++ [125,10]
def peNodes : List Nat := sourceIds ++ [125]

def om (o : Arithmetic α) (s : α) (j : Nat) : List α→α
  | [] => s
  | a::as => om o (o.add s (o.mul a (o.lit 1 (j+1)))) (j+1) as

def om0 (o : Arithmetic α) (as : List α) := om o (o.lit 0 1) 0 as

/-- Ascending coefficients of the square, with the exact source's addition order. -/
def sq6 (o : Arithmetic α) (a0 a1 a2 a3 a4 a5 : α) : List α := [
  (o.mul a0 a0),
  (o.add (o.mul a0 a1) (o.mul a1 a0)),
  (o.add (o.add (o.mul a0 a2) (o.mul a1 a1)) (o.mul a2 a0)),
  (o.add (o.add (o.add (o.mul a0 a3) (o.mul a1 a2)) (o.mul a2 a1)) (o.mul a3 a0)),
  (o.add (o.add (o.add (o.add (o.mul a0 a4) (o.mul a1 a3)) (o.mul a2 a2)) (o.mul a3 a1)) (o.mul a4 a0)),
  (o.add (o.add (o.add (o.add (o.add (o.mul a0 a5) (o.mul a1 a4)) (o.mul a2 a3)) (o.mul a3 a2)) (o.mul a4 a1)) (o.mul a5 a0)),
  (o.add (o.add (o.add (o.add (o.mul a1 a5) (o.mul a2 a4)) (o.mul a3 a3)) (o.mul a4 a2)) (o.mul a5 a1)),
  (o.add (o.add (o.add (o.mul a2 a5) (o.mul a3 a4)) (o.mul a4 a3)) (o.mul a5 a2)),
  (o.add (o.add (o.mul a3 a5) (o.mul a4 a4)) (o.mul a5 a3)),
  (o.add (o.mul a4 a5) (o.mul a5 a4)),
  (o.mul a5 a5)
]

def leftShift (o : Arithmetic α) (y : α) (p : List α) :=
  o.add (om0 o (o.lit 0 1 :: p)) (o.neg (o.mul y (om0 o p)))

def guRef : Ref := ev arRef (some 3) (gIds.map some)
def geRef : Ref := ev arRef (some 10) (gIds.map some)
def g0Ref : Ref := om0 arRef (gIds.map some)
def g1Ref : Ref := bm arRef (arRef.lit 0 1) 0 (gIds.map some)
def sqRef : Ref := om0 arRef (sq6 arRef
  (some 106) (some 107) (some 108) (some 109) (some 110) (some 111))
def kuRef : Ref := ev arRef (some 3) (poly arRef (puNodes.map some))
def keRef : Ref := ev arRef (some 10) (poly arRef (peNodes.map some))
def iuRef : Ref := leftShift arRef (some 7) (poly arRef (puNodes.map some))
def ieRef : Ref := leftShift arRef (some 7) (poly arRef (peNodes.map some))

theorem gu_check : guRef=some 1113 := by decide +kernel
theorem ge_check : geRef=some 1121 := by decide +kernel
theorem g0_check : g0Ref=some 137 := by decide +kernel
theorem g1_check : g1Ref=some 151 := by decide +kernel
theorem sq_check : sqRef=some 1103 := by decide +kernel
theorem ku_check : kuRef=some 1209 := by decide +kernel
theorem ke_check : keRef=some 1217 := by decide +kernel
theorem iu_check : iuRef=some 1252 := by decide +kernel
theorem ie_check : ieRef=some 1287 := by decide +kernel

#print axioms gu_check
#print axioms ge_check
#print axioms g0_check
#print axioms g1_check
#print axioms sq_check
#print axioms ku_check
#print axioms ke_check
#print axioms iu_check
#print axioms ie_check

end ERKPhysical.FinalQuadratic

