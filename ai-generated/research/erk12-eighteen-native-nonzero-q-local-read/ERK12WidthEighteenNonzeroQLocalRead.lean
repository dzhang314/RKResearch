module
public import ERKNativeBlockNumerator
public import ERK12WidthEighteenQZeroConstantMatching
public import ERKNativeClockBlockEventSet
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Original unevaluated paid numerator relation. The actual
weighted head is present even when it vanishes at one clock. -/
def SharpDelayedNumerator (A : Matrix (Fin 18) (Fin 18) K)
    (b g w η : Fin 18 → K) (α : K) (Q : K[X]) : Prop :=
  unitSixModel A=sharpNormalizedTerminal b+g+weightedEval (nodes A) w Q+α • η

/-- The exact delayed relation is visible on each original
prefix fibre, including foreign poles and numeric zero. -/
theorem actual_delayed_original_block_relation
    {cut : Fin 18} {g w η : Fin 18 → K} {α : K} {Q : K[X]}
    (core : g ∈ sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (rel : SharpDelayedNumerator A b g w η α Q) (a : K) :
    blockMatch (nodes A) ((a*originalLobattoClockD a) • (1:Fin 18 → K)-Q.eval a • w)
      (sharpRawAnchoredBalanced A b) a cut.val := by
  refine ⟨g,core,fun i old atA=>?_⟩
  change g i=((a*originalLobattoClockD a) • (1:Fin 18 → K)-Q.eval a • w) i
  have input : unitSixModel A i=a*originalLobattoClockD a := by
    rw [unitSixModel_at]
    simp only [atA,originalLobattoClockD]
  have read := congrFun rel i
  have tr := sharp_normalizedTerminal_early_zero (b:=b) (show i < cut from old)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tr,late i old,mul_zero,zero_add,add_zero,
    input,weightedEval_apply,atA] at read
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  linear_combination -read

def sharpCoprimeNumeratorEventData (Q : K[X]) (w : Fin 18 → K) (a : K) :
    Fin 18 → K :=
  if Q.eval a=0 then w else if a=0 then 0 else 1

def sharpCoprimeNumeratorEvents (A : Matrix (Fin 18) (Fin 18) K) (b w : Fin 18 → K)
    (Q : K[X]) (n : Fin 18) : Finset K :=
  clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
    (sharpCoprimeNumeratorEventData Q w) n.val

/-- Actual two-feature read equals the normalized numerator
root condition at each detected prefix clock. The coprime
guard only excludes nonzero common D/Q roots; it does not
remove foreign Q poles or an observable numeric-zero head.
Both lawful normalized numerator formulas satisfy the two
explicit polynomial evaluation premises. -/
theorem actual_coprime_normalized_numerator_read
    {cut : Fin 18} {g w η : Fin 18 → K} {α : K} {Q : K[X]}
    (core : g ∈ sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (noc : ∀ x ≠ (0:K),originalLobattoClockD x=0 → Q.eval x ≠ 0)
    (f p num : K[X]) (f0 : f.eval 0=0)
    (norm : ∀ x : K,Q.eval x*f.eval x+(x*originalLobattoClockD x)*p.eval x=x*num.eval x)
    (atOrigin : Q.eval 0=0 → num.eval 0=originalLobattoClockD 0*p.eval 0)
    (a : K) :
    blockMatch (nodes A) (evalNodes A f+weightedEval (nodes A) w p)
      (sharpRawAnchoredBalanced A b) a cut.val ↔
      (a ∈ sharpCoprimeNumeratorEvents A b w Q cut → num.eval a=0) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let F := f.eval a • (1:Fin 18 → K)+p.eval a • w
  have hmatch : blockMatch c (evalNodes A f+weightedEval c w p) U a cut.val ↔
      blockMatch c F U a cut.val :=
    blockMatch_read_congr (fun i _ h=>by
      simp only [F,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
        evalNodes_apply,weightedEval_apply]
      change f.eval (c i)+p.eval (c i)*w i=f.eval a+p.eval a*w i
      rw [h])
  have event : a ∈ sharpCoprimeNumeratorEvents A b w Q cut ↔
      ¬blockMatch c (sharpCoprimeNumeratorEventData Q w a) U a cut.val :=
    mem_clock_block_event_set
  rw [hmatch,event]
  have paid := actual_delayed_original_block_relation core late rel a
  by_cases qz : Q.eval a=0
  · rw [sharpCoprimeNumeratorEventData,if_pos qz]
    have scalar : blockMatch c F U a cut.val ↔ p.eval a=0 ∨ blockMatch c w U a cut.val := by
      by_cases az : a=0
      · subst a
        rw [show F=p.eval 0 • w by simp [F,f0]]
        exact blockMatch_scaled_read_iff_zero_or_match
      · have nz : a*originalLobattoClockD a ≠ 0 :=
          mul_ne_zero az (fun dz=>noc a az dz qz)
        rw [qz,zero_smul,sub_zero] at paid
        exact blockMatch_two_read_at_clear_constant ((blockMatch_nonzero_smul_read nz).mp paid)
    have coeff : p.eval a=0 ↔ num.eval a=0 := by
      by_cases az : a=0
      · subst a
        have d0 : originalLobattoClockD (0:K)≠0 := by norm_num [originalLobattoClockD]
        rw [atOrigin qz]
        exact ⟨fun e=>by rw [e,mul_zero],fun e=>(mul_eq_zero.mp e).resolve_left d0⟩
      · have e := norm a
        rw [qz,zero_mul,zero_add,mul_assoc] at e
        have v := mul_left_cancel₀ az e
        have d0 : originalLobattoClockD a≠0 := fun dz=>noc a az dz qz
        rw [←v]
        exact ⟨fun e=>by rw [e,mul_zero],fun e=>(mul_eq_zero.mp e).resolve_left d0⟩
    rw [scalar,coeff]
    constructor
    · rintro (zero|hidden) h
      · exact zero
      · exact (h hidden).elim
    · intro h
      by_cases hidden : blockMatch c w U a cut.val
      · exact Or.inr hidden
      · exact Or.inl (h hidden)
  · rw [sharpCoprimeNumeratorEventData,if_neg qz]
    by_cases az : a=0
    · subst a
      rw [if_pos rfl]
      have hide : blockMatch c F U 0 cut.val := by
        apply (blockMatch_two_read_eliminate_head qz paid).mpr
        left
        rw [f0,mul_zero,zero_mul,zero_mul,add_zero]
      exact ⟨fun _ h=>(h blockMatch_zero_read).elim,fun _=>hide⟩
    · rw [if_neg az,blockMatch_two_read_eliminate_head qz paid,norm a]
      constructor
      · rintro (zero|hide) visible
        · exact (mul_eq_zero.mp zero).resolve_left az
        · exact (visible hide).elim
      · intro h
        by_cases hide : blockMatch c 1 U a cut.val
        · exact Or.inr hide
        · exact Or.inl (by rw [h hide,mul_zero])

#print axioms actual_delayed_original_block_relation
#print axioms actual_coprime_normalized_numerator_read
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
