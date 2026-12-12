module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ProjectionExpr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! All four J/W legs use one power of the diagonal per slot.
The clean front weights are linear in u; the rear weights are
cubic in the puncture v−1. No polynomial slot is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0 ArchiveQ0.ExteriorPencil.NormalizedColumns

variable {R : Type*} [CommRing R]

def i38LegPower (head : Bool) (i : Fin 4) : ℕ :=
  (if head then 2 else 3)-i.val

def i38StockLeg (g u : R) (w head : Bool) : Fin 4→R :=
  if w then a01PairVectors (rearHop g u) (rearHead g u) head
  else a01PairVectors (baseHop g) (reducedClock g u) head

def i38CleanLegTable : Bool→Bool→Fin 4→ℤ×ℤ
  | false,false=>![(-1,0),(3,0),(-3,0),(1,0)]
  | false,true=>![(-1,1),(3,-2),(-2,1),(0,0)]
  | true,false=>![(-2,-6),(0,10),(10,-8),(-8,4)]
  | true,true=>![(2,6),(2,-4),(-8,4),(0,0)]

def i38CleanLegWeight (u : R) (w head : Bool) (i : Fin 4) : R :=
  let c:=i38CleanLegTable w head i
  (c.1:R)+(c.2:R)*u

/-- Coefficient index in each row is the degree of the rear
puncture. Each original slot still has its own diagonal power. -/
def i38RearLegTable : Bool→Bool→Fin 4→Fin 4→ℤ
  | false,false=>![![-1,0,0,0],![3,0,0,0],![-3,0,0,0],![1,0,0,0]]
  | false,true=>![![0,1,0,0],![1,-2,0,0],![-1,1,0,0],![0,0,0,0]]
  | true,false=>![![0,-2,-4,-2],![-2,-2,6,6],![2,4,0,-6],![0,0,-2,2]]
  | true,true=>![![0,2,4,2],![2,4,-2,-4],![0,0,-2,2],![0,0,0,0]]

def i38RearLegWeight (y : R) (w head : Bool) (i : Fin 4) : R :=
  let c:=i38RearLegTable w head i
  (((c 3:R)*y+(c 2:R))*y+(c 1:R))*y+(c 0:R)

private theorem i38_clean_head_weights (g u : R) (clean : u^2=1+2*u) :
    a0 g u=(2+6*u)*g^2 ∧ a1 g u=(2-4*u)*g ∧ a2 u=4*u-8 := by
  have f : (2*u-1)*(u-2)=4-u := by linear_combination 2*clean
  have h : (u-1)^2=2 := by linear_combination clean
  refine ⟨?_,?_,?_⟩
  · rw [a0,clean]
    linear_combination (4*g^2)*clean
  · calc
      _=(-2*g*u)*((2*u-1)*(u-2)) := by unfold a1; ring
      _=_ := by rw [f]; linear_combination (2*g)*clean
  · rw [a2,h]
    ring

theorem i38_clean_leg_weight_read (g u : R) (clean : u^2=1+2*u)
    (w head : Bool) (i : Fin 4) :
    i38StockLeg g u w head i=i38CleanLegWeight u w head i*g^i38LegPower head i := by
  obtain ⟨u₀,u₁,u₂⟩:=i38_clean_head_weights g u clean
  cases w <;> cases head <;> fin_cases i <;>
    norm_num [i38StockLeg,a01PairVectors,baseHop,reducedClock,rearHop,rearHead,
      u₀,u₁,u₂,i38CleanLegWeight,i38CleanLegTable,i38LegPower] <;> ring

theorem i38_rear_leg_weight_read (g y : R) (w head : Bool) (i : Fin 4) :
    i38StockLeg g (1+y) w head i=i38RearLegWeight y w head i*g^i38LegPower head i := by
  cases w <;> cases head <;> fin_cases i <;>
    norm_num [i38StockLeg,a01PairVectors,baseHop,reducedClock,rearHop,rearHead,a0,a1,a2,
      i38RearLegWeight,i38RearLegTable,i38LegPower] <;> ring

open SmallProjectiveCubicCut

theorem i38_stock_leg_expr_read {m : ℕ} (env : Fin m→R) (g u : I38Expr m) (w head : Bool) (i : Fin 4) :
    i38ExprRead env ((if w then i38WLegs g u else i38JLegs g u) head i)=
      i38StockLeg (i38ExprRead env g) (i38ExprRead env u) w head i := by
  cases w
  · exact congrFun (congrFun (i38_J_legs_read env g u) head) i
  · exact congrFun (congrFun (i38_W_legs_read env g u) head) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
