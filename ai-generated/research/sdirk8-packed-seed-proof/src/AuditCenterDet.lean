module

public import AuditQuadraticFitA

@[expose] public section

/-! The gap determinant and the first pivot at every selector root.
The degree-7 pivot uses seven fraction-free Euclidean steps; its inverse
is not needed. The quotient in the grid is only a kernel-computed guess. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterRank

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.Packing (Expr)
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.MovingCubic (part)
open CubicCoeffGate (a D)
open QuadraticFit (gate eval_of_paid)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times
local infixr:72 " ⊙ " => Packing.Expr.coeff

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- The gap entries at z=y/13, scaled by 5040*13^7, then 1,D,D².
def ff : ZP := [-1632960*13^7,3810240*13^6,-2487240*13^5,665910*13^4,
  -84966*13^3,5439*13^2,-168*13,2]
def fg0 : ZP := [0,816480*13^6,-1224720*13^5,563220*13^4,-108612*13^3,
  9702*13^2,-396*13,6]
def fg1 : ZP := [-1632960*13^7,2993760*13^6,-1489320*13^5,293580*13^4,
  -26250*13^3,1064*13^2,-16*13]
def gg0 : ZP := [0,0,-272160*13^5,294840*13^4,-101304*13^3,14364*13^2,-864*13,18]
def gg1 : ZP := [0,1632960*13^6,-1905120*13^5,650160*13^4,-87192*13^3,4872*13^2,-96*13]
def gg2 : ZP := [-1632960*13^7,2177280*13^6,-763560*13^5,102690*13^4,-5712*13^3,112*13^2]

def A : Expr := .atom ff
def B : Expr := D ⊙ .atom fg0 ⊞ a ⊠ .atom fg1
def C : Expr := (D^2) ⊙ .atom gg0 ⊞ a ⊠ (D ⊙ .atom gg1 ⊞ a ⊠ .atom gg2)
def det := A ⊠ C ⊟ B ⊠ B

-- The result is certified only by its last constant.  Reduction preserves
-- every common root even without a leading coefficient or degree proof.
def pr (p q : ZP) (n k : Nat) : ZP :=
  reduce q n k (scale (q[n]!^k) p)
def descend : Nat → ZP → ZP → ZP
  | 0, _, q => q
  | n+1, p, q => descend n q (pr p q (n+1) 2)
def last : ZP := descend 6 ff (pr P ff 7 22)
def nonzeroConstant (p : ZP) : Bool := decide (p.headD 0 ≠ 0) && zeroed p.tail

theorem pr_zero {K : Type*} [CommRing K] {y : K} {p q : ZP}
    (hp : eval p y = 0) (hq : eval q y = 0) (n k : Nat) :
    eval (pr p q n k) y = 0 := by
  rw [pr, eval_reduce hq, eval_scale, hp, mul_zero]

theorem descend_zero {K : Type*} [CommRing K] {y : K} {p q : ZP}
    (hp : eval p y = 0) (hq : eval q y = 0) (n : Nat) :
    eval (descend n p q) y = 0 := by
  induction n generalizing p q with
  | zero => exact hq
  | succ n ih => exact ih hq (pr_zero hp hq _ _)

theorem eval_nonzero {K : Type*} [CommRing K] [CharZero K] {p : ZP}
    (h : nonzeroConstant p = true) (y : K) : eval p y ≠ 0 := by
  cases p with
  | nil => simp [nonzeroConstant] at h
  | cons x p =>
    have hx : x ≠ 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    rw [eval, eval_zeroed (show zeroed p = true from (Bool.and_eq_true_iff.mp h).2),
      mul_zero, add_zero]
    exact Int.cast_ne_zero.mpr hx

private theorem checked : nonzeroConstant last = true := by decide +kernel

theorem A_ne {K : Type*} [CommRing K] [CharZero K] {y : K} (root : eval P y = 0) :
    Packing.read y A ≠ 0 := by
  intro h
  exact eval_nonzero checked y (descend_zero (show eval ff y = 0 from h)
    (pr_zero root (show eval ff y = 0 from h) 7 22) 6)

def test := gate det 1 39
def grid := part (-33) 11 ++ part (-22) 11 ++ part (-11) 11 ++ part 0 11 ++
            part 11 11 ++ part 22 12

private theorem distinct : grid.Nodup := by decide +kernel
private theorem size : budget test ≤ grid.length := by decide +kernel
private theorem l0 : check test (part (-33) 11) = true := by decide +kernel
private theorem l1 : check test (part (-22) 11) = true := by decide +kernel
private theorem l2 : check test (part (-11) 11) = true := by decide +kernel
private theorem l3 : check test (part 0 11) = true := by decide +kernel
private theorem l4 : check test (part 11 11) = true := by decide +kernel
private theorem l5 : check test (part 22 12) = true := by decide +kernel

theorem paid : check test grid = true := by
  simp only [grid, check_append, l0, l1, l2, l3, l4, l5]
  rfl

theorem det_zero {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    Packing.read y det = 0 :=
  eval_of_paid root distinct size paid

#print axioms A_ne
#print axioms det_zero
end RKResearch.Certified.SDIRK8ACWordWitness.CenterRank
