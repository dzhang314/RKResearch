module
public import ERK12WidthEighteenLobattoIntervalTapeSound
public import ERK12WeightXOneMinusXFixedFive
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals

open Polynomial GaussIntervals CardinalPair
open scoped Classical
noncomputable section

def lobattoLower (j : Nat) : ℝ :=
  ((lobattoBox j).lo:ℝ)/((lobattoBox j).den:ℝ)

def lobattoUpper (j : Nat) : ℝ :=
  ((lobattoBox j).hi:ℝ)/((lobattoBox j).den:ℝ)

private theorem fine_lobatto_order (i : Fin 5) :
    0< lobattoLower (i.val+1) ∧ lobattoLower (i.val+1)< lobattoUpper (i.val+1) ∧
     lobattoUpper (i.val+1)< 1 := by
  fin_cases i <;> norm_num [lobattoLower,lobattoUpper,lobattoBox,GaussIntervals.D]

private theorem fine_lobatto_adjacent (i j : Fin 5) (lt : i< j) :
    lobattoUpper (i.val+1)< lobattoLower (j.val+1) := by
  change i.val< j.val at lt
  fin_cases i <;> fin_cases j <;> norm_num at lt <;>
    norm_num [lobattoLower,lobattoUpper,lobattoBox,GaussIntervals.D]

private theorem fine_lobatto_endpoint_sign (i : Fin 5) :
    originalLobattoClockD (lobattoLower (i.val+1))*
      originalLobattoClockD (lobattoUpper (i.val+1))< 0 := by
  fin_cases i <;> norm_num [lobattoLower,lobattoUpper,lobattoBox,GaussIntervals.D,originalLobattoClockD]

private theorem fine_lobatto_root_exists (i : Fin 5) :
    ∃ x : ℝ,lobattoLower (i.val+1)< x ∧ x< lobattoUpper (i.val+1) ∧ originalLobattoClockD x=0 := by
  have co : Continuous (originalLobattoClockD : ℝ→ℝ) := by
    change Continuous (fun x : ℝ=>132*x^5-330*x^4+300*x^3-120*x^2+20*x-1)
    have c5 : Continuous (fun x : ℝ=>132*x^5) := continuous_const.mul (continuous_id.pow 5)
    have c4 : Continuous (fun x : ℝ=>330*x^4) := continuous_const.mul (continuous_id.pow 4)
    have c3 : Continuous (fun x : ℝ=>300*x^3) := continuous_const.mul (continuous_id.pow 3)
    have c2 : Continuous (fun x : ℝ=>120*x^2) := continuous_const.mul (continuous_id.pow 2)
    have c1 : Continuous (fun x : ℝ=>20*x) := continuous_const.mul continuous_id
    exact (((((c5.sub c4).add c3).sub c2).add c1).sub continuous_const)
  have room := (fine_lobatto_order i).2.1.le
  rcases mul_neg_iff.mp (fine_lobatto_endpoint_sign i) with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨x,xs,r⟩ := intermediate_value_Ioo' room co.continuousOn ⟨r,l⟩
    exact ⟨x,xs.1,xs.2,r⟩
  · obtain ⟨x,xs,r⟩ := intermediate_value_Ioo room co.continuousOn ⟨l,r⟩
    exact ⟨x,xs.1,xs.2,r⟩

/-- Existence and exhaustiveness of the five exact rational real
boxes for the fixed polynomial. No root order in a tableau is
assumed, and no overlap between distinct projection boxes is used. -/
theorem real_lobatto_five_exact_boxes :
    ∃ z : Fin 5→ℝ,StrictMono z ∧
      (∀ i,lobattoLower (i.val+1)< z i ∧ z i< lobattoUpper (i.val+1)) ∧
      ∀ x : ℝ,originalLobattoClockD x=0 ↔ ∃ i,z i=x := by
  choose z l r root using fine_lobatto_root_exists
  have increasing : StrictMono z := fun i j lt=>(r i).trans ((fine_lobatto_adjacent i j lt).trans (l j))
  let P := fixedLobattoFive ℝ
  have nz : P≠0 := by
    intro gone
    have e := fixed_lobatto_five_eval (1:ℝ)
    change P.eval 1=originalLobattoClockD 1 at e
    rw [gone,eval_zero] at e
    norm_num [originalLobattoClockD] at e
  refine ⟨z,increasing,fun i=>⟨l i,r i⟩,fun x=>⟨?_,?_⟩⟩
  · intro xroot
    by_contra none
    let S := Finset.univ.image z
    have s5 : S.card=5 := by
      change (Finset.univ.image z).card=5
      rw [Finset.card_image_of_injective _ increasing.injective,Finset.card_univ,Fintype.card_fin]
    have notOld : x∉S := by
      intro h
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
      exact none ⟨j,e⟩
    let T := insert x S
    have t6 : T.card=6 := by
      change (insert x S).card=6
      rw [Finset.card_insert_of_notMem notOld,s5]
    have d : P.degree< (T.card:WithBot ℕ) := by
      rw [degree_eq_natDegree nz,t6]
      exact_mod_cast Nat.lt_succ_of_le (fixed_lobatto_five_natDegree_le (K:=ℝ))
    apply nz
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T d
    intro u hu
    change (fixedLobattoFive ℝ).eval u=0
    rw [fixed_lobatto_five_eval]
    rcases Finset.mem_insert.mp hu with rfl|old
    · exact xroot
    · obtain ⟨j,_,e⟩ := Finset.mem_image.mp old
      rw [←e]
      exact root j
  · rintro ⟨i,rfl⟩
    exact root i

theorem lobatto_interior_bounds (i : Fin 5) {x : ℝ}
    (lo : lobattoLower (i.val+1)< x) (hi : x< lobattoUpper (i.val+1)) : 0< x ∧ x< 1 :=
  ⟨(fine_lobatto_order i).1.trans lo,hi.trans (fine_lobatto_order i).2.2⟩

theorem lobatto_interior_holds (i : Fin 5) {x : ℝ}
    (lo : lobattoLower (i.val+1)< x) (hi : x< lobattoUpper (i.val+1)) :
    Holds (lobattoBox (i.val+1)) x := by
  have den : 0< ((lobattoBox (i.val+1)).den:ℝ) := by
    fin_cases i <;> norm_num [lobattoBox,GaussIntervals.D]
  refine ⟨den,?_,?_⟩
  · have read := (div_le_iff₀ den).mp lo.le
    simpa only [mul_comm] using read
  · have read := (le_div_iff₀ den).mp hi.le
    simpa only [mul_comm] using read

#print axioms real_lobatto_five_exact_boxes
#print axioms lobatto_interior_holds

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals
end
