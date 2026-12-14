module

public import IntegerPolyExprGridObservation
public import AuditSlot9Horner
public import RKCert.ReviewedNative.SDIRK8PrimitiveFData
public import RKCert.ReviewedNative.SDIRK8PrimitiveASquareScales

@[expose] public section

/-! Four reduced coefficient equations. K's residue is spelled exactly
as in CondensedK to avoid importing the constructor into closed arithmetic.
The only evidence used for each quotient is the checked integer grid. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open IntegerPolyRootReplay.Packing (Expr)
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.PackedResidueProduct (candidates unpack)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times
local infixr:72 " ⊙ " => Packing.Expr.coeff

def v (t : Value) : Expr := t.content ⊙ .atom t.residue
def f (j : Int) (q : Value) : Expr := .times (.atom [j,-1]) (v q)
def obs (u : CenteredF.OtherData.Observation) : Value := ⟨u.localScale,u.residue⟩
def q0 := obs CenteredF.OtherData.q0
def q1 := obs CenteredF.OtherData.q1
def q2 := obs CenteredF.OtherData.q2
def q3 := obs CenteredF.OtherData.q3
def ell : Value := ⟨PrimitiveF.Data.ellContent,PrimitiveF.Data.ellResidue⟩
def delta : Value := ⟨PrimitiveF.Data.deltaCommon*PrimitiveF.Data.deltaObs.localScale,
  PrimitiveF.Data.deltaObs.residue⟩

def f0 := f 26 q0
def f1 := f 104 q1
def f2 := f 182 q2
def d : Int := Slot9Horner.clock.content
def D : Int := 13*d

def kt : Value :=
  ⟨ell.content * delta.content,
    (candidates 1248 28 P ell.residue
      (scale (-1) delta.residue)).2⟩

def c0 := (Slot9Horner.taps[0]'(by decide)).1
def c1 := (Slot9Horner.taps[1]'(by decide)).1
def c2 := (Slot9Horner.taps[2]'(by decide)).1
def c3 := (Slot9Horner.taps[3]'(by decide)).1

def divided (s : Int) (t : Value) : Expr := (t.content / s) ⊙ .atom t.residue

theorem splits :
    d^3*(c0.content / d^3) = c0.content ∧ d^2*(c1.content / d^2) = c1.content ∧
    d*(c2.content / d) = c2.content := by decide +kernel

def e0 : Expr :=
  (13^2) ⊙ v kt ⊠ (140 ⊙ f0 ⊞ 140 ⊙ f1 ⊞ 44 ⊙ f2) ⊟
    (28*13^3) ⊙ v c3 ⊟ divided (d^3) c0

def e1 : Expr :=
  (-13) ⊙ v kt ⊠ (55 ⊙ f0 ⊞ 160 ⊙ f1 ⊞ 55 ⊙ f2) ⊞
    (39*13^2) ⊙ v c3 ⊟ divided (d^2) c1

def e2 : Expr :=
  v kt ⊠ (5 ⊙ f0 ⊞ 20 ⊙ f1 ⊞ 11 ⊙ f2) ⊟ (12*13) ⊙ v c3 ⊟ divided d c2

def ad := add (scale PrimitiveF.Data.centerContent PrimitiveF.Data.centerResidue) [4*D]
def a : Expr := .atom ad
def z : Expr := d ⊙ .atom [0,1]
def δ : Expr := v delta
def central := sub (scale 2 ad) [0,d]
def sq : Expr :=
  let input := central.map (fun c => c / PrimitiveASquare.inputContent)
  let ans := (candidates 1152 28 P input input).2
  (PrimitiveASquare.inputContent * PrimitiveASquare.inputContent *
    PrimitiveASquare.localContent) ⊙ .atom (ans.map (fun c => c / PrimitiveASquare.localContent))
def b4 : Expr := sq ⊞ 4 ⊙ a ⊠ z ⊟ z ⊠ z
def const (r : Int) : Expr := .atom [r]

def n4 : Expr :=
  4 ⊙ (const (315*D) ⊟ 170 ⊙ z) ⊠ δ ⊟ 80 ⊙ v kt ⊞
    (2295*D) ⊙ ((const (132*D) ⊟ 9 ⊙ z) ⊠ b4 ⊞
      (4*D) ⊙ (42 ⊙ z ⊟ const (710*D)) ⊠ a ⊞
      (4*D^2) ⊙ (const (504*D) ⊞ 4 ⊙ z))

def arm (w j s t : Int) (u : Expr) : Expr :=
  (w*d) ⊙ (68 ⊙ δ ⊟ (54*(17*j-54)*D) ⊙
    (b4 ⊟ (4*s*D) ⊙ a ⊞ const (4*t*D^2))) ⊠ u

def e3 : Expr :=
  36 ⊙ n4 ⊠ v q3 ⊞ 17 ⊙
    (arm 5 1 11 28 f0 ⊞ arm 20 4 8 7 f1 ⊞ arm 11 7 5 4 f2) ⊟ 68 ⊙ v c3

/-- One content guess shared by all four residuals, not an axiom. -/
def g : Int := kt.content *
  65730640352593017193719639979729823142170792915456086115088075164433341422813330412352005045754341718328746707812463929670976922661683200000000

/-- Evaluating at ±B separates even and odd digits at base B². No
bound, rounding, exact division, or polynomial degree is trusted here. -/
def guess (p : Expr) : ZP :=
  let b := (1 : Int) <<< 768
  let t := fun x : Int => Packing.read x p / (g * eval P x)
  let r := t b
  let s := t (-b)
  let even := unpack 1536 15 ((r+s)/2)
  let odd := unpack 1536 15 ((r-s)/(2*b))
  ((even.zip odd).flatMap (fun z => [z.1,z.2])).take 29

def gate (p : Expr) : Expr := p ⊟ .atom P ⊠ g ⊙ .atom (guess p)
def part (k : Int) : List Int := (List.range 19).map (fun j => k + Int.ofNat j)
def grid : List Int := part (-28) ++ part (-9) ++ part 10
theorem distinct : grid.Nodup := by decide +kernel

def Paid (p : Expr) : Prop :=
  budget (gate p) ≤ grid.length ∧ check (gate p) grid = true

theorem eval_of_paid {K : Type*} [CommRing K] {y : K} (root : eval P y = 0)
    {p : Expr} (ok : Paid p) : Packing.read y p = 0 := by
  have h := eval_zero y distinct ok.1 ok.2
  simpa only [gate, Packing.read, root, zero_mul, sub_zero] using h

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def Hit (p : Expr) (k : Int) : Prop := check (gate p) (part k) = true

theorem pay (p : Expr) (size : budget (gate p) ≤ grid.length)
    (l : Hit p (-28)) (m : Hit p (-9)) (r : Hit p 10) : Paid p := by
  unfold Hit at l m r
  exact ⟨size, by simp only [grid, check_append, l, m, r]; rfl⟩

private theorem left0 : Hit e0 (-28) := by unfold Hit; decide +kernel
private theorem middle0 : Hit e0 (-9) := by unfold Hit; decide +kernel
private theorem right0 : Hit e0 10 := by unfold Hit; decide +kernel
theorem e0_paid : Paid e0 := pay e0 (by decide +kernel) left0 middle0 right0

private theorem left1 : Hit e1 (-28) := by unfold Hit; decide +kernel
private theorem middle1 : Hit e1 (-9) := by unfold Hit; decide +kernel
private theorem right1 : Hit e1 10 := by unfold Hit; decide +kernel
theorem e1_paid : Paid e1 := pay e1 (by decide +kernel) left1 middle1 right1

private theorem left2 : Hit e2 (-28) := by unfold Hit; decide +kernel
private theorem middle2 : Hit e2 (-9) := by unfold Hit; decide +kernel
private theorem right2 : Hit e2 10 := by unfold Hit; decide +kernel
theorem e2_paid : Paid e2 := pay e2 (by decide +kernel) left2 middle2 right2

private theorem left3 : Hit e3 (-28) := by unfold Hit; decide +kernel
private theorem middle3 : Hit e3 (-9) := by unfold Hit; decide +kernel
private theorem right3 : Hit e3 10 := by unfold Hit; decide +kernel
theorem e3_paid : Paid e3 := pay e3 (by decide +kernel) left3 middle3 right3

theorem eval_gates {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    Packing.read y e0 = 0 ∧ Packing.read y e1 = 0 ∧
    Packing.read y e2 = 0 ∧ Packing.read y e3 = 0 :=
  ⟨eval_of_paid root e0_paid, eval_of_paid root e1_paid,
    eval_of_paid root e2_paid, eval_of_paid root e3_paid⟩

#print axioms eval_gates
end RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate
