module
public import ERK12QZeroRoundedRealSound
public import ERK12QZeroFineBoxChecks
public import ERK12WidthEighteenLobattoRealRootBoxes
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open WidthEighteen WidthEighteen.LobattoIntervals CardinalPair
open Polynomial
open scoped Classical
noncomputable section

private theorem fine_scaled_integer_value (n : Int) :
    (rootNumerator n:ℝ)=(scale:ℝ)^5*originalLobattoClockD ((n:ℝ)/(scale:ℝ)) := by
  have slope : (scale:ℝ)≠0 := ne_of_gt scale_pos_real
  simp only [rootNumerator,originalLobattoClockD,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  field_simp

def fineLower (i : Fin 5) : ℝ := ((fineBox i.val).lo:ℝ)/(scale:ℝ)
def fineUpper (i : Fin 5) : ℝ := ((fineBox i.val).hi:ℝ)/(scale:ℝ)

private theorem fine_box_real_bracket (i : Fin 5) :
    fineLower i < fineUpper i ∧
      originalLobattoClockD (fineLower i)*originalLobattoClockD (fineUpper i)<0 := by
  obtain ⟨_,sep,_,op⟩ := all_fine_brackets i
  have sepR : ((fineBox i.val).lo:ℝ) < ((fineBox i.val).hi:ℝ) := by exact_mod_cast sep
  have opR : (rootNumerator (fineBox i.val).lo:ℝ)*(rootNumerator (fineBox i.val).hi:ℝ) < 0 := by
    exact_mod_cast op
  rw [fine_scaled_integer_value,fine_scaled_integer_value] at opR
  have z : (((scale:ℝ)^5*(scale:ℝ)^5) *
      (originalLobattoClockD (fineLower i)*originalLobattoClockD (fineUpper i))) < 0 := by
    simp only [fineLower,fineUpper]
    convert opR using 1
    ring
  exact ⟨(div_lt_div_iff_of_pos_right scale_pos_real).mpr sepR,
    (mul_neg_iff.mp z).resolve_right (fun h=>
      (not_lt_of_ge (mul_pos (pow_pos scale_pos_real _) (pow_pos scale_pos_real _)).le) h.1) |>.2⟩

private theorem fine_box_actual_root (i : Fin 5) :
    ∃ x : ℝ,fineLower i < x ∧ x < fineUpper i ∧ originalLobattoClockD x=0 := by
  have Cx : Continuous (fun x : ℝ=>x) := continuous_id
  have co : Continuous (originalLobattoClockD : ℝ→ℝ) := by
    change Continuous (fun x : ℝ=>132*x^5-330*x^4+300*x^3-120*x^2+20*x-1)
    have c5 : Continuous (fun x : ℝ=>132*x^5) := continuous_const.mul (Cx.pow 5)
    have c4 : Continuous (fun x : ℝ=>330*x^4) := continuous_const.mul (Cx.pow 4)
    have c3 : Continuous (fun x : ℝ=>300*x^3) := continuous_const.mul (Cx.pow 3)
    have c2 : Continuous (fun x : ℝ=>120*x^2) := continuous_const.mul (Cx.pow 2)
    have c1 : Continuous (fun x : ℝ=>20*x) := continuous_const.mul Cx
    exact (((((c5.sub c4).add c3).sub c2).add c1).sub continuous_const)
  obtain ⟨box,sign⟩ := fine_box_real_bracket i
  rcases mul_neg_iff.mp sign with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨x,xs,r⟩ := intermediate_value_Ioo' box.le co.continuousOn ⟨r,l⟩
    exact ⟨x,xs.1,xs.2,r⟩
  · obtain ⟨x,xs,r⟩ := intermediate_value_Ioo box.le co.continuousOn ⟨l,r⟩
    exact ⟨x,xs.1,xs.2,r⟩

/-- Ordered interval labels here refer only to the fixed real
root enumeration, not to physical stage order. -/
theorem fine_real_lobatto_grid :
    ∃ z : Fin 5 → ℝ,StrictMono z ∧
      (∀ i,RealHolds (fineBox i.val) (z i)) ∧
      ∀ x,originalLobattoClockD x=0 ↔ ∃ j,z j=x := by
  choose z lo hi root using fine_box_actual_root
  have strictly (i j : Fin 5) (lt : i < j) : z i < z j := by
    have sep : ((fineBox i.val).hi:ℝ) < ((fineBox j.val).lo:ℝ) := by
      exact_mod_cast fine_boxes_separated i j lt
    exact (hi i).trans ((div_lt_div_iff_of_pos_right scale_pos_real).mpr sep |>.trans (lo j))
  have inc : StrictMono z := fun i j e=>strictly i j e
  have certified (i : Fin 5) : RealHolds (fineBox i.val) (z i) := by
    have left := (div_lt_iff₀ scale_pos_real).mp (lo i)
    have right := (lt_div_iff₀ scale_pos_real).mp (hi i)
    exact ⟨by simpa only [mul_comm] using left.le,by simpa only [mul_comm] using right.le⟩
  obtain ⟨old,oldLT,_,oldGrid⟩ := real_lobatto_five_exact_boxes
  have oldRead (i : Fin 5) : ∃ j,old j=z i := (oldGrid _).mp (root i)
  choose loc binding using oldRead
  have inj : Function.Injective loc := by
    intro i j H
    apply inc.injective
    rw [←binding i,←binding j,H]
  have all : Function.Surjective loc := Finite.surjective_of_injective inj
  refine ⟨z,inc,certified,fun x=>⟨?_,?_⟩⟩
  · intro d
    obtain ⟨k,h⟩ := (oldGrid x).mp d
    obtain ⟨j,jk⟩ := all k
    exact ⟨j,by rw [←binding j,jk,h]⟩
  · rintro ⟨j,rfl⟩
    exact root j

#print axioms fine_real_lobatto_grid

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
