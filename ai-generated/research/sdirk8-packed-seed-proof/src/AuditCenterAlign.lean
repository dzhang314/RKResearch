module

public import AuditCenterDet
public import AuditQuadraticFitML

@[expose] public section
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterRank

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.Packing (Expr)
open IntegerPolyRootReplay.PackedResidueProduct
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.MovingCubic (part)
open CubicCoeffGate (a z D kt const v)
open QuadraticFit (gate eval_of_paid qM u4 pairM sqM S0 S1)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times
local infixr:72 " ⊙ " => Packing.Expr.coeff

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2112

def m : Expr := .atom IntegerGuard.md
def W := 2 ⊙ m ⊟ z
def M := m ⊟ a
def Em := 17 ⊙ m ⊟ const (54*D)
def d6 := (30*D) ⊙ A ⊠ M ⊞ B ⊠ Em

-- W^4 from the existing pair. mw,m2w,m3w read W times (2m)^j.
def s2 := pairM ⊞ (S0 ⊞ S1) ⊠ sqM ⊟ S0 ⊠ S1
def mw := W ⊠ z ⊞ sqM
def m2w := W ⊠ (sqM ⊞ z ⊠ z) ⊞ 2 ⊙ z ⊠ sqM
def m3w := s2 ⊞ 3 ⊙ z ⊠ W ⊠ sqM ⊞ 3 ⊙ z ⊠ z ⊠ sqM ⊞ z ⊠ z ⊠ z ⊠ W
def Fw := (-432*D^3) ⊙ W ⊞ (396*D^2) ⊙ mw ⊟ (57*D) ⊙ m2w ⊞ 2 ⊙ m3w
def MHw := (-72*D^2) ⊙ a ⊠ W ⊞ (const (36*D^2) ⊞ (30*D) ⊙ a) ⊠ mw ⊟
  (const (15*D) ⊞ 2 ⊙ a) ⊠ m2w ⊞ m3w
def Nw := (6*D) ⊙ A ⊠ MHw ⊟ B ⊠ Fw

def kq := candidates 2112 28 P kt.residue qM.residue
def Lq : Expr := (kt.content*qM.content) ⊙ .atom kq.2

private theorem eq_kq : packedEq 2112 P kt.residue qM.residue kq.1 kq.2 := by
  unfold packedEq
  decide +kernel
private theorem small_kq : coefficientCost P kt.residue qM.residue kq.1 kq.2 < 2^2112 := by
  decide +kernel

theorem Lq_read {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    Packing.read y Lq = Packing.read y (v kt) * Packing.read y (v qM) := by
  simp only [Lq, v, Packing.read, Int.cast_mul, remainder_sound root eq_kq small_kq]
  ac_rfl

def align := 45 ⊙ Lq ⊠ Nw ⊟ 2 ⊙ d6 ⊠ v u4
def ga := kt.content*qM.content*PrimitiveMArm.pairOut.content
def alignTest := gate align ga 88
def alignGrid := part (-58) 5 ++ part (-53) 5 ++ part (-48) 5 ++ part (-43) 5 ++ part (-38) 5 ++
  part (-33) 5 ++ part (-28) 5 ++ part (-23) 5 ++ part (-18) 5 ++ part (-13) 5 ++
  part (-8) 5 ++ part (-3) 5 ++ part 2 5 ++ part 7 5 ++ part 12 5 ++
  part 17 5 ++ part 22 5 ++ part 27 5 ++ part 32 5 ++ part 37 5 ++
  part 42 5 ++ part 47 5 ++ part 52 5 ++ part 57 1

private theorem nd : alignGrid.Nodup := by decide +kernel
private theorem sz : budget alignTest ≤ alignGrid.length := by decide +kernel
private theorem b0 : check alignTest (part (-58) 5) = true := by decide +kernel
private theorem b1 : check alignTest (part (-53) 5) = true := by decide +kernel
private theorem b2 : check alignTest (part (-48) 5) = true := by decide +kernel
private theorem b3 : check alignTest (part (-43) 5) = true := by decide +kernel
private theorem b4 : check alignTest (part (-38) 5) = true := by decide +kernel
private theorem b5 : check alignTest (part (-33) 5) = true := by decide +kernel
private theorem b6 : check alignTest (part (-28) 5) = true := by decide +kernel
private theorem b7 : check alignTest (part (-23) 5) = true := by decide +kernel
private theorem b8 : check alignTest (part (-18) 5) = true := by decide +kernel
private theorem b9 : check alignTest (part (-13) 5) = true := by decide +kernel
private theorem b10 : check alignTest (part (-8) 5) = true := by decide +kernel
private theorem b11 : check alignTest (part (-3) 5) = true := by decide +kernel
private theorem b12 : check alignTest (part 2 5) = true := by decide +kernel
private theorem b13 : check alignTest (part 7 5) = true := by decide +kernel
private theorem b14 : check alignTest (part 12 5) = true := by decide +kernel
private theorem b15 : check alignTest (part 17 5) = true := by decide +kernel
private theorem b16 : check alignTest (part 22 5) = true := by decide +kernel
private theorem b17 : check alignTest (part 27 5) = true := by decide +kernel
private theorem b18 : check alignTest (part 32 5) = true := by decide +kernel
private theorem b19 : check alignTest (part 37 5) = true := by decide +kernel
private theorem b20 : check alignTest (part 42 5) = true := by decide +kernel
private theorem b21 : check alignTest (part 47 5) = true := by decide +kernel
private theorem b22 : check alignTest (part 52 5) = true := by decide +kernel
private theorem b23 : check alignTest (part 57 1) = true := by decide +kernel

theorem alignPaid : check alignTest alignGrid = true := by
  simp only [alignGrid, check_append, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]
  rfl

theorem align_zero {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    Packing.read y align = 0 := eval_of_paid root nd sz alignPaid

#print axioms align_zero
end RKResearch.Certified.SDIRK8ACWordWitness.CenterRank
