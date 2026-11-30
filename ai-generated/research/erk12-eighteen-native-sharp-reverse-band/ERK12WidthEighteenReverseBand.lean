module
public import ERK12WidthEighteenLagged
public import RKCert.ReviewedNative.ReverseUnitQuadratic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K]

private theorem clock_power_value {s : ℕ} (c v : Fin s→K) (k : ℕ) (i : Fin s) :
    (diag c^k) v i=c i^k*v i := by
  rw [diag,LinearMap.pow_mulLeft]
  rfl

/-- A clock orbit over the genuine physical vector space is its
bounded weighted-evaluation image. This does not require nonzero
weights or enough distinct nodes for interpolation. -/
theorem weightedBand_eq_actual_clock_chain {s : ℕ} (c v : Fin s→K) (n : ℕ) :
    weightedBand c v n=chain (diag c) (⊥ : Submodule K (Fin s→K)) v n := by
  let U : Submodule K (Fin s→K) := chain (diag c) ⊥ v n
  have mono (k : ℕ) (a : K) :
      weightedEval c v (monomial k a)=a • (diag c^k) v := by
    ext i
    simp only [weightedEval_apply,eval_monomial,Pi.smul_apply,smul_eq_mul,clock_power_value]
    rw [mul_assoc]
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change weightedEval c v (ofFn n a)∈U
    rw [ofFn_eq_sum_monomial,map_sum]
    apply U.sum_mem
    intro j _
    rw [mono]
    exact U.smul_mem _ (((clock_chain_le_iff (T:=diag c) (U:=⊥) (w:=v) n).mp le_rfl).2
      _ j.isLt)
  · apply (clock_chain_le_iff n).mpr
    refine ⟨bot_le,fun k hk=>?_⟩
    exact mem_weightedBand.mpr ⟨monomial k 1,(degree_monomial_le _ _).trans_lt
      (by exact_mod_cast hk),(mono k 1).trans (one_smul _ _)⟩

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The literal column form of the actual row h=2bYA−bY². -/
theorem quadratic_seed_literal :
    quadraticSeed A b=(2:K) • mat A.transpose (diag (reflectedClock A) b) -
      diag (reflectedClock A) (diag (reflectedClock A) b) := by
  have r₁ : reflectedStageWeight A b 1=diag (reflectedClock A) b := by
    ext i
    simp [reflectedStageWeight,mul_comm]
  have r₂ : reflectedStageWeight A b (1+1)=diag (reflectedClock A) (diag (reflectedClock A) b) := by
    ext i
    simp only [reflectedStageWeight,diag_apply]
    ring
  change reflectedStageRow A b 1 =
    (2:K) • (A.transpose *ᵥ diag (reflectedClock A) b) -
      diag (reflectedClock A) (diag (reflectedClock A) b)
  rw [reflectedStageRow,r₁,r₂]
  simp only [Nat.reduceAdd,Nat.cast_ofNat]

/-- Rewriting the oriented transpose gives the literal row read bY A,
with the physical ordering and the actual reflected clock unchanged. -/
theorem quadratic_seed_literal_row :
    quadraticSeed A b=(2:K) • (diag (reflectedClock A) b ᵥ* A) -
      diag (reflectedClock A) (diag (reflectedClock A) b) := by
  rw [quadratic_seed_literal,mat_apply,Matrix.mulVec_transpose]

private theorem reverse_step_clock (n : ℕ)
    (cap : finrank K (back A b (n+1))≤finrank K (back A b n)+1)
    (escape : ¬ (back A b n).map (diag (reflectedClock A))≤back A b n) :
    back A b (n+1)=back A b n ⊔ (back A b n).map (diag (reflectedClock A)) := by
  let U := back A b n
  let US := U ⊔ U.map (diag (reflectedClock A))
  have inc : US≤back A b (n+1) :=
    sup_le (adjointFlag_le_succ _ _) (adjointFlag_clock _ _)
  have lt : U<US := lt_of_le_of_ne le_sup_left
    (fun e=>escape ((show U.map (diag (reflectedClock A))≤US from le_sup_right).trans e.ge))
  have add := Submodule.finrank_lt_finrank_of_lt lt
  change back A b (n+1)=US
  exact (Submodule.eq_of_le_of_finrank_le inc (by
    change finrank K (back A b (n+1))≤finrank K US
    change finrank K (back A b (n+1))≤finrank K U+1 at cap
    omega)).symm

private theorem back_zero_of_seed (first : firstSeed A b=0) : back A b 0=⊥ := by
  change K∙firstSeed A b=⊥
  rw [first,Submodule.span_zero_singleton]

private theorem back_one_of_seed (first : firstSeed A b=0) :
    back A b 1=K∙quadraticSeed A b := by
  change back A b 0 ⊔ (back A b 0).map (mat A.transpose) ⊔
    (back A b 0).map (diag (reflectedClock A)) ⊔ (K∙quadraticSeed A b)=_
  rw [back_zero_of_seed first]
  simp

variable [CharZero K]

/-- The actual sharp reverse flags are exactly the polynomial marks of
the physical quadratic residual, through the full annihilator. -/
theorem actual_sharp_reverse_h_band
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    (∀ n≤4, back A b n=weightedBand (reflectedClock A) (quadraticSeed A b) n) ∧
      annih (treeSpace A 6)=weightedBand (reflectedClock A) (quadraticSeed A b) 4 ∧
      5≤(weightedSites (reflectedClock A) (quadraticSeed A b)).card := by
  obtain ⟨_,_,first,_,measured,ranks,_⟩ := exists_actual_great_six_terminal ha ho f6
  let T := diag (reflectedClock A)
  let h := quadraticSeed A b
  have primRank (n : ℕ) (hn : n≤4) : finrank K (primitiveBack A b n)=n := by
    rw [←(measured.flagExact n hn).1]
    exact ranks n hn
  have largerEscape (n : ℕ) (lo : 2≤n) (hi : n≤3) :
      ¬ (back A b n).map T≤back A b n := by
    rw [(measured.flagExact n (by omega)).1]
    intro stable
    have g := reverse_clock_invariant_gain ha ho n (by omega) stable
    rw [primRank n (by omega),primRank (n+1) (by omega)] at g
    omega
  have residual (n : ℕ) (pos : 1≤n) (hi : n≤4) :
      UnitQuadratic.normalizedResidual A b n∈back A b n := by
    rw [(measured.flagExact n hi).1]
    have r := adjointFlag_credit (A:=A) (b:=b) (monomialCredit A b) (n-1)
      (monomial_mem_credit (A:=A) (b:=b) (n-1) n (by omega))
    rw [show n-1+1=n by omega] at r
    exact (primitiveBack A b n).smul_mem _ r
  have firstEscape : ¬ (back A b 1).map T≤back A b 1 :=
    UnitQuadratic.localized_native_reverse_impossible ha ho (by decide) first ranks
      (largerEscape 2 (by decide) (by decide)) (largerEscape 3 (by decide) (by decide))
      (residual 2 (by decide) (by decide)) (residual 3 (by decide) (by decide))
  have filled (n : ℕ) (hn : n≤4) : back A b n=chain T ⊥ h n := by
    induction n with
    | zero => exact back_zero_of_seed first
    | succ n ih =>
      by_cases one : n=0
      · subst n
        rw [back_one_of_seed first]
        simp [chain,h]
      · have escape : ¬ (back A b n).map T≤back A b n := by
          by_cases e : n=1
          · simpa only [e] using firstEscape
          · exact largerEscape n (by omega) (by omega)
        have cap : finrank K (back A b (n+1))≤finrank K (back A b n)+1 := by
          rw [ranks (n+1) hn,ranks n (by omega)]
        rw [reverse_step_clock n cap escape,ih (by omega)]
        exact clock_chain_next (T:=T) (U:=⊥) (w:=h) (by simp) (by omega)
  have band (n : ℕ) (hn : n≤4) : back A b n=weightedBand (reflectedClock A) h n :=
    (filled n hn).trans (weightedBand_eq_actual_clock_chain _ _ _).symm
  have whole : annih (treeSpace A 6)=weightedBand (reflectedClock A) h 4 :=
    measured.backFull.symm.trans (band 4 (by decide))
  refine ⟨band,whole,?_⟩
  by_contra! small
  change (weightedSites (reflectedClock A) h).card<5 at small
  have equ := weightedBand_eq_range (reflectedClock A) h 4 (by omega)
  apply actual_great_six_reflected_annihilator_escape ha ho f6
  rw [whole,equ]
  rintro _ ⟨u,hu,rfl⟩
  exact weighted_range_clock (reflectedClock A) h hu

/-- A row in the actual sharp full annihilator cannot be supported on
one reflected clock. This follows by four omitted-root evaluations
of a genuine degree-at-most-three multiplier, not from whole-room
noninvariance alone. -/
theorem actual_sharp_no_one_clock_annihilator
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) {u : Fin 18→K}
    (hp : u∈annih (treeSpace A 6)) {a : K}
    (atOne : ∀ i,reflectedClock A i≠a → u i=0) : u=0 := by
  obtain ⟨_,whole,distinct⟩ := actual_sharp_reverse_h_band ha ho f6
  rw [whole] at hp
  obtain ⟨P,degree,rfl⟩ := mem_weightedBand.mp hp
  let S := weightedSites (reflectedClock A) (quadraticSeed A b)
  let Q := S.erase a
  have enough : 4≤Q.card := by
    change 5≤S.card at distinct
    by_cases ha : a∈S
    · rw [show Q.card=S.card-1 from Finset.card_erase_of_mem ha]
      omega
    · rw [show Q=S from Finset.erase_eq_of_notMem ha]
      omega
  have z : P=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero Q
    · exact degree.trans_le (by exact_mod_cast enough)
    · intro x hx
      have h := Finset.mem_erase.mp hx
      obtain ⟨i,nonzero,clock⟩ := mem_weightedSites.mp h.2
      have val := atOne i (by rw [clock]; exact h.1)
      rw [weightedEval_apply,clock] at val
      exact (mul_eq_zero.mp val).resolve_right nonzero
  rw [z,map_zero]

#print axioms weightedBand_eq_actual_clock_chain
#print axioms quadratic_seed_literal_row
#print axioms actual_sharp_reverse_h_band
#print axioms actual_sharp_no_one_clock_annihilator

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
