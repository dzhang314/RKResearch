module

public import AuditCubicReadouts
public import AuditFixedCubic
public import AuditMovingCubic
public import RKCert.ReviewedNative.SDIRK8PrimitiveAPairChainData

@[expose] public section

/-! Reflected fit at the first moving clock. Reuse the centered square
and pair, the four cubic outputs 6–9, and the common grid theorem. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open IntegerPolyRootReplay.Packing (Expr)
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.MovingCubic (s6 k6 part)
open CubicCoeffGate (v d D a z sq b4 const ell δ)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times
local infixr:72 " ⊙ " => Packing.Expr.coeff

def u9 := Slot9Horner.out
def u8 := FixedCubic.out 52 140608
def u7 := FixedCubic.out 91 274625
def u6 := MovingCubic.out 6 s6 k6
def γ := u9.content
def va := d^3 * u6.content / γ

theorem scales : u8.content = 64*γ ∧ u7.content = 125*γ ∧
    γ * va = d^3 * u6.content := by decide +kernel

def w0 : Expr := .atom [26,-1]
def w1 : Expr := .atom [104,-1]
def w2 : Expr := .atom [182,-1]
def b0 : Expr := .atom [143,-1]
def b1 := w1
def b2 : Expr := .atom [65,-1]
def G := w0 ⊠ w1 ⊠ w2 ⊠ b0 ⊠ b1 ⊠ b2
def S0 := (d^2) ⊙ (w0 ⊠ w0)
def S1 := (d^2) ⊙ (w1 ⊠ w1)
def S2 := (d^2) ⊙ (w2 ⊠ w2)

def c0 := .atom u9.residue ⊠ w1 ⊠ w2 ⊠ b0
def c1 := 256 ⊙ .atom u8.residue ⊠ w0 ⊠ w2 ⊠ b1
def c2 := 275 ⊙ .atom u7.residue ⊠ w0 ⊠ w1 ⊠ b2

-- pair = (s-S0)(s-S1) modulo P; only linear factors need multiplying.
def X0 (s pair : Expr) := pair ⊟ (312*d^2) ⊙ b1 ⊠ (s ⊟ S1)
def X1 (s pair : Expr) := pair ⊟ (156*d^2) ⊙ b0 ⊠ (s ⊟ S0)
def fit (s pair : Expr) := c0 ⊠ X0 s pair ⊞ c1 ⊠ X1 s pair ⊞ c2 ⊠ pair

def pairA := v PrimitiveAPairChain.pairOut
def ew2 := 17 ⊙ b4 ⊟ 2 ⊙ (17 ⊙ z ⊞ const (108*D)) ⊠ a ⊞ (108*D) ⊙ z
def n108 := 40 ⊙ δ ⊞ (135*D) ⊙ (9 ⊙ b4 ⊟ (168*D) ⊙ a ⊟ const (16*D^2))
def Fa := 15 ⊙ ew2 ⊠ fit sq pairA ⊟ (16*va) ⊙ G ⊠ n108 ⊠ .atom u6.residue
def ga := 2 * ell.content * PrimitiveF.Data.centerContent * PrimitiveAPairChain.pairOut.content

/-- Guess one low digit by cancelling powers 1 through 9 in ten samples.
No division, size or interpolation property is trusted. -/
def base : Int := 1 <<< 448

def peel : Nat → (Int → Int) → ZP → ZP
  | 0, _, cs => cs.reverse
  | n+1, f, cs =>
    let t := 10*f 1 - 45*f 2 + 120*f 3 - 210*f 4 + 252*f 5 -
      210*f 6 + 120*f 7 - 45*f 8 + 10*f 9 - f 10
    let x := t - (((t + ((1 : Int) <<< 4479)) >>> 4480) <<< 4480)
    peel n (fun j => (f j - x)/(j*base)) (x::cs)

def guess (p : Expr) (g : Int) (n : Nat) :=
  peel n (fun j => Packing.read (j*base) p / (g * eval P (j*base))) []

def gate (p : Expr) (g : Int) (n : Nat) :=
  p ⊟ .atom P ⊠ g ⊙ .atom (guess p g n)

theorem eval_of_paid {K : Type*} [CommRing K] {y : K} (root : eval P y = 0)
    {p : Expr} {g : Int} {n : Nat} {nodes : ZP} (distinct : nodes.Nodup)
    (size : budget (gate p g n) ≤ nodes.length) (paid : check (gate p g n) nodes = true) :
    Packing.read y p = 0 := by
  simpa only [gate, Packing.read, root, zero_mul, sub_zero] using eval_zero y distinct size paid

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def testA := gate Fa ga 59
def gridA := part (-43) 10 ++ part (-33) 10 ++ part (-23) 10 ++
  part (-13) 10 ++ part (-3) 10 ++ part 7 10 ++ part 17 10 ++ part 27 10 ++ part 37 7

private theorem distinctA : gridA.Nodup := by decide +kernel
private theorem sizeA : budget testA ≤ gridA.length := by decide +kernel
private theorem hit0 : check testA (part (-43) 10) = true := by decide +kernel
private theorem hit1 : check testA (part (-33) 10) = true := by decide +kernel
private theorem hit2 : check testA (part (-23) 10) = true := by decide +kernel
private theorem hit3 : check testA (part (-13) 10) = true := by decide +kernel
private theorem hit4 : check testA (part (-3) 10) = true := by decide +kernel
private theorem hit5 : check testA (part 7 10) = true := by decide +kernel
private theorem hit6 : check testA (part 17 10) = true := by decide +kernel
private theorem hit7 : check testA (part 27 10) = true := by decide +kernel
private theorem hit8 : check testA (part 37 7) = true := by decide +kernel

theorem paidA : check testA gridA = true := by
  simp only [gridA, check_append, hit0, hit1, hit2, hit3, hit4, hit5, hit6, hit7, hit8]
  rfl

theorem eval_Fa {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    Packing.read y Fa = 0 :=
  eval_of_paid root distinctA sizeA paidA

#print axioms scales
#print axioms eval_Fa
end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
