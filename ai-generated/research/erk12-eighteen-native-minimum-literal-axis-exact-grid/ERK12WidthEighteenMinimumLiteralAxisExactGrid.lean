module
public import ERK12WidthEighteenMinimumLiteralAxisEntireRaw
public import ERK12WeightXOneMinusXFixedFive
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Original nonunit clocks with a nonzero signed aggregate weight.
The reflected floor detects this set, not just all physical rows. -/
def originalOffUnitSignedScores (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) : Finset K := by
  classical
  exact (effectiveReflectedScores (reflectedClock A) b).image (fun a=>1-a)

variable [CharZero K]

/-- All six nonunit Lobatto labels score in the original entirely
raw literal-axis tableau. The proof uses the signed score floor
and exhaustion by a degree-six polynomial; it neither orders the
physical rows nor assumes positivity or simple signed supports. -/
theorem actual_minimum_literal_axis_entire_raw_exact_grid
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    (originalOffUnitSignedScores A b).card=6 ∧
      ∀ x : K,x∈originalOffUnitSignedScores A b ↔
        x=0 ∨ originalLobattoClockD x=0 := by
  classical
  let S := originalOffUnitSignedScores A b
  let y := reflectedClock A
  let P : K[X] := X*fixedLobattoFive K
  obtain ⟨unit,_,support⟩ :=
    actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have roots (x : K) : P.eval x=0 ↔ x=0 ∨ originalLobattoClockD x=0 := by
    change ((X:K[X])*fixedLobattoFive K).eval x=0 ↔ x=0 ∨ originalLobattoClockD x=0
    rw [eval_mul,eval_X,fixed_lobatto_five_eval,mul_eq_zero]
  have nz : P≠0 := by
    have atOne : P.eval 1=1 := by
      change ((X:K[X])*fixedLobattoFive K).eval 1=1
      rw [eval_mul,eval_X,fixed_lobatto_five_eval]
      norm_num [originalLobattoClockD]
    intro z
    rw [z,eval_zero] at atOne
    exact zero_ne_one atOne
  have degree : P.natDegree≤6 := by
    have l : P.natDegree≤(X:K[X]).natDegree+(fixedLobattoFive K).natDegree := natDegree_mul_le
    rw [natDegree_X] at l
    have five := fixed_lobatto_five_natDegree_le (K:=K)
    omega
  have isInj : Function.Injective (fun a : K=>1-a) := by
    intro a x same
    simpa only [sub_sub_cancel] using congrArg (fun z : K=>1-z) same
  have enough : 6≤S.card := by
    change 6≤((effectiveReflectedScores (reflectedClock A) b).image (fun a=>1-a)).card
    rw [Finset.card_image_of_injective _ isInj]
    exact actual_reflected_signed_scores ho
  have atRoot (x : K) (hx : x∈S) : P.eval x=0 := by
    change x∈(effectiveReflectedScores y b).image (fun a=>1-a) at hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a0,mass⟩ := mem_effectiveReflectedScores.mp ha
    obtain ⟨i,ci,active⟩ := clockPool_live_witness mass
    have live := (mul_ne_zero_iff.mp active).2
    have other : i≠t := by
      intro equal
      subst i
      apply a0
      rw [←ci]
      change (1:K)-nodes A t=0
      rw [unit,sub_self]
    have original : nodes A i=1-a := by
      rw [←ci]
      change nodes A i=1-(1-nodes A i)
      rw [sub_sub_cancel]
    rw [←original,roots]
    exact (support i other live).2
  have cap : S.card≤6 := by
    by_contra! many
    apply nz
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    · rw [degree_eq_natDegree nz]
      exact_mod_cast (degree.trans_lt many)
    · exact atRoot
  refine ⟨le_antisymm cap enough,fun x=>⟨fun h=>(roots x).mp (atRoot x h),?_⟩⟩
  intro fixed
  change x∈S
  by_contra absent
  let T := insert x S
  have seven : T.card=7 := by
    change (insert x S).card=7
    rw [Finset.card_insert_of_notMem absent,le_antisymm cap enough]
  apply nz
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
  · rw [degree_eq_natDegree nz,seven]
    exact_mod_cast Nat.lt_succ_of_le degree
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|hs
    · exact (roots _).mpr fixed
    · exact atRoot a hs

#print axioms actual_minimum_literal_axis_entire_raw_exact_grid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
