module
public import ERK12WidthEighteenSpreadCommonCardinalExits
public import ERK12WidthEighteenCommonClockOpening
public import ERKNativeBlockMatchFirstFailure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A loud-headed actual common-clock tie never contains the
true zero-numerator cardinal input, even when only one independent
read remains at the final measured cut. Either the tie fails at
a literal subsequent row and completes, or the same tie would
make the localized input clear the whole measured cut. -/
theorem actual_spread_common_tie_is_transverse
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut base : Fin 18} (before : base≤cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ z : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (noClear : ¬blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ cut.val)
    (tie : blockMatch (nodes A) (1-z • w) (sharpRawAnchoredBalanced A b) γ base.val)
    (loud : ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ base.val) :
    ¬blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ base.val := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let f := (cardinalInput γ).eval γ
  intro localized
  have q := (blockMatch_two_feature_read_with_tie tie loud f (p.eval γ)).mp localized
  have headRead : p.eval γ=-(f*z) := by linear_combination q
  have eq : f • (1:Fin 18→K)+p.eval γ • w=f • (1-z • w) := by
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,headRead,Pi.one_apply,smul_eq_mul]
    ring
  have last : ¬blockMatch c (1-z • w) U γ cut.val := by
    intro t
    have test := blockMatch_smul_read f t
    rw [←eq] at test
    exact noClear test
  obtain ⟨i,o,ib,oc,step,_,wasTie,failed⟩ := literal_first_block_match_failure before tie last
  have io : i≤o := by change i.val≤o.val; omega
  have indep := first_tie_failure_forces_independent_read (ib.trans io) tie loud failed
  have pre := blockMatch_smul_read f wasTie
  rw [←eq] at pre
  exact actual_spread_common_cardinal_cannot_reach_completed_model strict ho f6 io (by omega)
    (late.mono oc) line pure head core rel root root pd deflated pre indep

/-- Every actual shared fixed root has its first original
two-feature detection inside the genuine measured cut.
Its compatible line has a loud head and does not contain the
zero-numerator localized cardinal. This neither assumes nor
asserts that that particular line eventually completes. -/
theorem actual_spread_common_clock_has_transverse_first_opening
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (qd : Q.natDegree≤r) (common : Q.eval γ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (noClear : ¬blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ cut.val) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    ∃ i o : Fin 18,o ≤ cut ∧ o.val=i.val+1 ∧ c i=γ ∧
      blockMatch c 1 U γ i.val ∧ blockMatch c w U γ i.val ∧
      ¬blockMatch c w U γ o.val ∧ ∃ z : K,blockMatch c (1-z • w) U γ o.val ∧
        ¬blockMatch c ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w) U γ o.val := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  have atEnd : ¬(blockMatch c 1 U γ cut.val ∧ blockMatch c w U γ cut.val) := by
    intro both
    have pass := blockMatch_add_read (blockMatch_smul_read ((cardinalInput γ).eval γ) both.1)
      (blockMatch_smul_read (p.eval γ) both.2)
    exact noClear pass
  obtain ⟨i,o,oc,step,label,oldOne,oldHead,fail⟩ :=
    literal_first_of_two_block_match_failures cut atEnd
  have io : i≤o := by change i.val≤o.val; omega
  have headFail : ¬blockMatch c w U γ o.val := by
    intro clear
    have oneFail : ¬blockMatch c 1 U γ o.val := fun still=>fail ⟨still,clear⟩
    exact (actual_spread_common_first_scalar_failure_needs_head strict ho f6 io (by omega)
      (late.mono oc) line pure head core rel root common qd oldOne oldHead oneFail) clear
  have somePair := blockMatch_nontrivial_pair_after_first_step i oldOne oldHead
  rw [←step] at somePair
  obtain ⟨z,tie⟩ := blockMatch_normalized_tie_from_loud_head headFail somePair
  refine ⟨i,o,oc,step,label,oldOne,oldHead,headFail,z,tie,?_⟩
  exact actual_spread_common_tie_is_transverse strict ho f6 oc
    late line pure head core rel root pd deflated noClear tie headFail

#print axioms actual_spread_common_tie_is_transverse
#print axioms actual_spread_common_clock_has_transverse_first_opening
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
