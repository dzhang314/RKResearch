module

public import AuditCenterAlign

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterRank

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.Packing (Expr)
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.MovingCubic (part)
open CubicCoeffGate (a z D const sq b4)
open QuadraticFit (gate eval_of_paid pairM triM sqM S0 S1 S2)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times
local infixr:72 " ⊙ " => Packing.Expr.coeff

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- The even and odd powers of W in ((W+k)^3−36 D² (W+k))².
def k := z ⊟ const (8*D)
def kk := k ⊠ k
def h0 := kk ⊠ (kk ⊟ const (36*D^2)) ⊠ (kk ⊟ const (36*D^2))
def h1 := 2 ⊙ k ⊠ (kk ⊟ const (36*D^2)) ⊠ (3 ⊙ kk ⊟ const (36*D^2))
def h2 := 15 ⊙ kk ⊠ kk ⊟ (432*D^2) ⊙ kk ⊞ const (1296*D^4)
def h3 := 20 ⊙ kk ⊠ k ⊟ (288*D^2) ⊙ k
def h4 := 15 ⊙ kk ⊟ const (72*D^2)
def h5 := 6 ⊙ k
def s3 := S2 ⊠ pairM ⊟ triM ⊞ (S0 ⊞ S1) ⊠ s2 ⊟ S0 ⊠ S1 ⊠ sqM
def even := s3 ⊞ h4 ⊠ s2 ⊞ h2 ⊠ sqM ⊞ h0
def odd := h5 ⊠ s2 ⊞ h3 ⊠ sqM ⊞ h1
def so := h5 ⊠ s3 ⊞ h3 ⊠ s2 ⊞ h1 ⊠ sqM
def Wa := 2 ⊙ a ⊟ z
def t2 := 81 ⊙ ((sqM ⊞ sq) ⊠ (even ⊞ W ⊠ odd) ⊟ 2 ⊙ Wa ⊠ (W ⊠ even ⊞ so))
def cc := 4 ⊙ ((D^2) ⊙ .atom gg0 ⊞ D ⊙ a ⊠ .atom gg1) ⊞ b4 ⊠ .atom gg2
def quad := 4 ⊙ ((900*D^2) ⊙ A ⊠ M ⊠ M ⊞ (60*D) ⊙ B ⊠ Em ⊠ M) ⊞ cc ⊠ Em ⊠ Em

def dx := RationalResidue.denominator xiSeed
def X : Expr := .atom (clearDen dx xiSeed)
def pivot := (16*Int.ofNat dx*D^4) ⊙ quad ⊟ (9*5040*13^7) ⊙ X ⊠ t2
def gp := PrimitiveMArm.tripleOut.content
def pivotTest := gate pivot gp 85
def pivotGrid := part (-56) 5 ++ part (-51) 5 ++ part (-46) 5 ++ part (-41) 5 ++ part (-36) 5 ++
  part (-31) 5 ++ part (-26) 5 ++ part (-21) 5 ++ part (-16) 5 ++ part (-11) 5 ++
  part (-6) 5 ++ part (-1) 5 ++ part 4 5 ++ part 9 5 ++ part 14 5 ++
  part 19 5 ++ part 24 5 ++ part 29 5 ++ part 34 5 ++ part 39 5 ++
  part 44 5 ++ part 49 5 ++ part 54 3

private theorem nd : pivotGrid.Nodup := by decide +kernel
private theorem sz : budget pivotTest ≤ pivotGrid.length := by decide +kernel
private theorem b0 : check pivotTest (part (-56) 5) = true := by decide +kernel
private theorem b1 : check pivotTest (part (-51) 5) = true := by decide +kernel
private theorem b2 : check pivotTest (part (-46) 5) = true := by decide +kernel
private theorem b3 : check pivotTest (part (-41) 5) = true := by decide +kernel
private theorem b4 : check pivotTest (part (-36) 5) = true := by decide +kernel
private theorem b5 : check pivotTest (part (-31) 5) = true := by decide +kernel
private theorem b6 : check pivotTest (part (-26) 5) = true := by decide +kernel
private theorem b7 : check pivotTest (part (-21) 5) = true := by decide +kernel
private theorem b8 : check pivotTest (part (-16) 5) = true := by decide +kernel
private theorem b9 : check pivotTest (part (-11) 5) = true := by decide +kernel
private theorem b10 : check pivotTest (part (-6) 5) = true := by decide +kernel
private theorem b11 : check pivotTest (part (-1) 5) = true := by decide +kernel
private theorem b12 : check pivotTest (part 4 5) = true := by decide +kernel
private theorem b13 : check pivotTest (part 9 5) = true := by decide +kernel
private theorem b14 : check pivotTest (part 14 5) = true := by decide +kernel
private theorem b15 : check pivotTest (part 19 5) = true := by decide +kernel
private theorem b16 : check pivotTest (part 24 5) = true := by decide +kernel
private theorem b17 : check pivotTest (part 29 5) = true := by decide +kernel
private theorem b18 : check pivotTest (part 34 5) = true := by decide +kernel
private theorem b19 : check pivotTest (part 39 5) = true := by decide +kernel
private theorem b20 : check pivotTest (part 44 5) = true := by decide +kernel
private theorem b21 : check pivotTest (part 49 5) = true := by decide +kernel
private theorem b22 : check pivotTest (part 54 3) = true := by decide +kernel

theorem pivotPaid : check pivotTest pivotGrid = true := by
  simp only [pivotGrid, check_append, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22]
  rfl

theorem pivot_zero {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    Packing.read y pivot = 0 := eval_of_paid root nd sz pivotPaid

#print axioms pivot_zero
end RKResearch.Certified.SDIRK8ACWordWitness.CenterRank
