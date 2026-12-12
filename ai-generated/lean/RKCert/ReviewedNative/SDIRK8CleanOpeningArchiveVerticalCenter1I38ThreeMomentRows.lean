module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38AffineMomentRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FiveMomentBank
import Mathlib.Tactic.FinCases

@[expose] public section

/-! One shared staged consumer for any moment window of width
three. Six triangular row keys suffice, with no stored full
table values and no re-evaluation of certified affine rows. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)
open scoped BigOperators

variable {R : Type*} [CommRing R]

def i38ThreeMomentTime : Fin 6→ℕ := ![0,1,1,2,2,2]
def i38ThreeMomentRear : Fin 6→Fin 3 := ![0,0,1,0,1,2]

def i38ThreeMomentRearLift (r : Fin 3) : Fin 4 :=
  ⟨r.val,Nat.lt_trans r.isLt (by decide : 3<4)⟩

def i38ThreeMomentShift (k : Fin 6) : ℕ :=
  i38ThreeMomentTime k-(i38ThreeMomentRear k).val

def i38ThreeMomentScale (k : Fin 6) : ℕ :=
  7+95*i38ThreeMomentShift k

def i38ThreeMomentRows (rows : Fin 6→A01Scaled) (n : Fin 3) (r : Fin 4) : A01Scaled :=
  match n.val,r.val with
  | 0,0=>rows 0
  | 1,0=>rows 1
  | 1,1=>rows 2
  | 2,0=>rows 3
  | 2,1=>rows 4
  | 2,2=>rows 5
  | _,_=>a01ScaledCast 0

def i38ThreeMomentWindow (rows : Fin 6→A01Scaled) : A01Window :=
  fun n=>if h : n < 3 then i38JoinMomentRows n i38FiveRearPowers
    (i38ThreeMomentRows rows ⟨n,h⟩) else a01ScaledCast 0

theorem i38_three_moment_window_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (kind : MomentSlot) (wf wr rear front : Bool) (rows : Fin 6→A01Scaled)
    (weights : Fin 3→Fin 8→ℤ×ℤ)
    (weight_fit : ∀r k,weights r k=i38MomentWeightInt kind wf wr rear front (i38ThreeMomentRearLift r) k)
    (bound : ∀j k,(i38FiveGPowerBank k (i38ThreeMomentShift j)).exponent ≤ i38ThreeMomentScale j)
    (checks : ∀j,A01SameAtCommonScale
      (i38AffineMomentRow (i38ThreeMomentScale j) (weights (i38ThreeMomentRear j))
        i38FiveGPowerBank (i38ThreeMomentShift j)) (rows j)) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    A01WindowFits a u w 3 (i38ThreeMomentWindow rows)
      (a01PairTable G (historicalWord kind) (i38StockLeg G (C u) wf)
        (i38StockLeg G (1+C (d^2)*X) wr) rear front) := by
  let G:=centerOneI38FiveDiagonal a u w
  let d:=centerOneI38ScaleRead a u w
  have short (j : Fin 6) : i38ThreeMomentShift j < 5 := by fin_cases j <;> decide
  have rfit (j : Fin 6) : a01UnitRead a u w (rows j)=
      ∑ k : Fin 8,i38MomentAffineRead u
        (i38MomentWeightInt kind wf wr rear front (i38ThreeMomentRearLift (i38ThreeMomentRear j)) k)*
        (G^k.val).coeff (i38ThreeMomentShift j) := by
    have h:=i38_affine_moment_row_read a u w inverse clean (i38ThreeMomentScale j)
      (weights (i38ThreeMomentRear j)) i38FiveGPowerBank G (i38ThreeMomentShift j) (bound j)
      (fun k=>i38_five_G_power_bank_fits a u w inverse clean cubic k (i38ThreeMomentShift j) (short j))
    have e:=a01_same_at_common_scale_read a u w inverse clean cubic _ _ (checks j)
    rw [←e,h]
    simp only [weight_fit]
  have useRow (n : Fin 3) (r : Fin 4) (h : r.val≤n.val) :
      a01UnitRead a u w (i38ThreeMomentRows rows n r)=
        ∑ k : Fin 8,i38MomentAffineRead u (i38MomentWeightInt kind wf wr rear front r k)*
          (G^k.val).coeff (n.val-r.val) := by
    fin_cases n <;> fin_cases r <;>
      first | exact rfit 0 | exact rfit 1 | exact rfit 2 | exact rfit 3 | exact rfit 4 |
        exact rfit 5 | exact False.elim ((by decide : ¬ _ ≤ _) h)
  change A01WindowFits a u w 3 _ _
  intro n hn
  have e:=i38_join_moment_rows_read a u w inverse clean cubic G (d^2) i38FiveRearPowers
    (i38ThreeMomentRows rows ⟨n,hn⟩) kind wf wr rear front n
    (i38_five_rear_powers_read a u w inverse clean cubic) (useRow ⟨n,hn⟩)
  simpa only [i38ThreeMomentWindow,dif_pos hn] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
