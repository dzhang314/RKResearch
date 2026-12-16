module

public import RKCert.ReviewedNative.Chronological.AnchoredCausal
import RKCert.ReviewedNative.GradedSeparation
import RKCert.ReviewedNative.Chronological.JetReduction
import Mathlib.LinearAlgebra.Pi
import Lean.Elab.Tactic.Omega

public section

/-! # One isolated origin for either chronological direction -/

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {K : Type*} [Field K] {s d k e : ℕ}

local notation "F" => Stages K s
local notation "G" => Stages K (s+1)

/-- A rank test on the actual isolated-origin residual band, with
the physical primitive, paid last test and origin values intact. -/
@[expose] def ResidualBandRankRule (K : Type*) [Field K] (d k e : ℕ) : Prop :=
  ∀ {g : ℕ} (P : ResidualBand K d g),
    (∀ i j, i.val < j.val+e → P.B i j=0) →
    (∀ w∈P.W, w 0=0) →
    (∀ j, P.h 0 j=if j=0 then 1 else 0) → P.TopPaid → k≤g

/-- The two orientations differ only by the order of the physical rows.
The extra leading coordinate reads the constant term and is zero on both
defect spaces. At strict width seven the seven-jet test can replace the
top seed. -/
theorem virtual_origin_jump_of_band_rule (ord : Fin s ≃ Fin s)
    (U V : Submodule K F) (inc : U ≤ V) (T : F →ₗ[K] F) (gap : e ≤ 1)
    (tri : ∀ i (v : F), (∀ j, (ord j).val + e ≤ (ord i).val → v j = 0) → T v i = 0)
    (x : F) (E : Fin (d+1) → F)
    (sep : ∀ a : Fin (d+1) → K, a 0 = 0 → Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ i : Fin d, ((i.val+1 : ℕ) : K) • E i.succ = x * E i.castSucc)
    (prim : ∀ i : Fin d, E i.succ - T (E i.castSucc) ∈ V)
    (last : ((d+1 : ℕ) : K) • T (E (Fin.last d)) - x * E (Fin.last d) ∈ V ∨
      e = 1 ∧ d = 6 ∧ k = 2 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 7 → (n : K) ≠ 0)
    (rule : ResidualBandRankRule K d k e) : finrank K U + k ≤ finrank K V := by
  let lift : F →ₗ[K] G := LinearMap.vecCons 0 (LinearMap.funLeft K K ord.symm)
  let π : G →ₗ[K] F := LinearMap.funLeft K K (fun i => (ord i).succ)
  let S := lift.comp (T.comp π)
  let H (i : Fin (d+1)) : G := Matrix.vecCons (if i = 0 then 1 else 0) (E i ∘ ord.symm)
  have proj (u : F) : π (lift u) = u := by ext i; simp [π, lift]
  have basis (i) : π (H i) = E i := by ext j; simp [π, H]
  have first (i) : H i 0 = if i = 0 then 1 else 0 := rfl
  have vanish (W : Submodule K F) (v) (hv : v ∈ W.map lift) : v 0 = 0 := by
    obtain ⟨_, _, rfl⟩ := hv
    rfl
  have restore {u : G} (z : u 0 = 0) (h : π u ∈ V) : u ∈ V.map lift := by
    refine ⟨_, h, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact z.symm
    | succ i => simp [π, lift]
  have rank (W : Submodule K F) : finrank K (W.map lift) = finrank K W :=
    (Submodule.equivMapOfInjective lift (Function.LeftInverse.injective proj) W).finrank_eq.symm
  have step (i : Fin (s+1)) (v : G) (h : ∀ j : Fin (s+1), j.val + e ≤ i.val → v j = 0) : S v i = 0 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [S, lift, LinearMap.comp_apply, LinearMap.vecCons_apply, Matrix.cons_val_succ,
        LinearMap.funLeft_apply]
      exact tri _ _ (fun j hj => h (ord j).succ (by rw [Equiv.apply_symm_apply] at hj; simp only [Fin.val_succ]; omega))
  have weak : WeakCausal S := fun i v h => step i v (fun j hj => h j (by omega))
  have strict (he : e = 1) : StrictCausal S := fun i v h =>
    step i v (fun j hj => h j (by omega))
  have separate (a : Fin (d+1) → K) (ha : Fintype.linearCombination K H a ∈ U.map lift) : a = 0 := by
    change (∑ i, a i • H i) ∈ U.map lift at ha
    have z : a 0 = 0 := by simpa [Finset.sum_apply, first] using vanish U _ ha
    apply sep a z
    obtain ⟨u, hu, eq⟩ := ha
    have b := congrArg π eq
    rw [proj, map_sum] at b
    simp only [map_smul, basis] at b
    change (∑ i, a i • E i) ∈ U
    exact b ▸ hu
  have inc' : U.map lift ≤ V.map lift := Submodule.map_mono inc
  have t : U.map lift ≤ (V.map lift).comap S := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨T u, closedT hu, by simp [S, proj]⟩
  have diag (v : G) : π (lift x * v) = x * π v := by ext i; simp [π, lift]
  have c : U.map lift ≤ (V.map lift).comap (LinearMap.mulLeft K (lift x)) := by
    rintro _ ⟨u, hu, rfl⟩
    apply restore (u := lift x * lift u) (by simp [lift])
    rw [diag, proj]
    exact closedC hu
  have clk (i : Fin d) : ((i.val+1 : ℕ) : K) • H i.succ =
      LinearMap.mulLeft K (lift x) (H i.castSucc) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [first, lift]
    | succ j => simpa [H, lift] using congrFun (clock i) (ord.symm j)
  have pr (i : Fin d) : H i.succ - S (H i.castSucc) ∈ V.map lift := by
    apply restore (by simp [first, S, lift])
    rw [map_sub, basis, show π (S (H i.castSucc)) = T (E i.castSucc) by simp [S, proj, basis]]
    exact prim i
  rw [← rank U, ← rank V]
  rcases last with seed | ⟨he, rfl, rfl, units⟩
  · have top : ((d+1 : ℕ) : K) • S (H (Fin.last d)) - lift x * H (Fin.last d) ∈ V.map lift := by
      apply restore (by simp [S, lift])
      simpa only [S, map_sub, map_smul, LinearMap.comp_apply, basis, proj, diag] using seed
    obtain ⟨P,lower,strictBlock,anchorData,pay⟩ :=
      causal_residualBand_exists _ _ inc' S weak (lift x) H separate t c clk pr
    have causal (i j : Fin (d+1)) (ij : i.val<j.val+e) : P.B i j=0 := by
      by_cases ez : e=0
      · apply lower i j
        change i.val<j.val
        simpa only [ez,Nat.add_zero] using ij
      · have e₁ : e=1 := Nat.le_antisymm gap (Nat.pos_of_ne_zero ez)
        have ord : i.val<j.val+1 := e₁ ▸ ij
        exact strictBlock (strict e₁) i j (Nat.le_of_lt_succ ord)
    obtain ⟨values,hidden⟩ := anchorData (vanish U) (by simp [first])
    have gain := rule P causal (hidden (vanish V)) (fun j => (values j).trans (first j)) (pay top)
    have actual := Nat.add_le_add_right gain (finrank K (U.map lift))
    rw [Nat.sub_add_cancel (Submodule.finrank_mono inc')] at actual
    calc
      finrank K (U.map lift)+k = k+finrank K (U.map lift) := Nat.add_comm _ _
      _ ≤ finrank K (V.map lift) := actual
  · obtain ⟨P⟩ := compressedBand_exists _ _ inc' (vanish U) S (strict he) _ H first separate t c clk pr
    by_contra h
    have small : finrank K P.W ≤ 1 := P.rank.trans (by omega)
    let Q : CompressedBand K 6 1 :=
      ⟨P.h, P.x, P.B, P.W, small, P.first, P.independent, P.strict, P.clockDefect, P.primDefect⟩
    obtain ⟨J⟩ := Q.exists_raw
    exact J.impossible units

/-- The two orientations differ only by the order of the physical rows.
The extra leading coordinate reads the constant term and is zero on both
defect spaces. At strict width seven the seven-jet test can replace the
top seed. -/
theorem virtual_origin_jump (ord : Fin s ≃ Fin s)
    (U V : Submodule K F) (inc : U ≤ V) (T : F →ₗ[K] F) (gap : e ≤ 1)
    (tri : ∀ i (v : F), (∀ j, (ord j).val + e ≤ (ord i).val → v j = 0) → T v i = 0)
    (x : F) (E : Fin (d+1) → F)
    (sep : ∀ a : Fin (d+1) → K, a 0 = 0 → Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ i : Fin d, ((i.val+1 : ℕ) : K) • E i.succ = x * E i.castSucc)
    (prim : ∀ i : Fin d, E i.succ - T (E i.castSucc) ∈ V)
    (last : ((d+1 : ℕ) : K) • T (E (Fin.last d)) - x * E (Fin.last d) ∈ V ∨
      e = 1 ∧ d = 6 ∧ k = 2 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 7 → (n : K) ≠ 0)
    (width : 2*k*(k-e) + k + e ≤ d+1) : finrank K U + k ≤ finrank K V := by
  exact virtual_origin_jump_of_band_rule ord U V inc T gap tri x E sep closedT closedC clock prim last
    (fun P causal origin _ top => P.rank_of_telescope_width gap width causal origin top)

variable {p : ℕ}

/-- The same monomial moment test applies in both directions. Rescale
the columns only after choosing the physical witnesses. -/
theorem paid_moment_jump_of_band_rule (ord : Fin s ≃ Fin s)
    (U V : Submodule K F) (inc : U ≤ V) (T : F →ₗ[K] F) (gap : e ≤ 1)
    (tri : ∀ i (v : F), (∀ j, (ord j).val + e ≤ (ord i).val → v j = 0) → T v i = 0)
    (x : F) (h : ℕ → F) (clock : ∀ n, h (n+1) = x * h n)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (w : ℕ → F →ₗ[K] K)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0)
    (square : 2*d ≤ p) (edge : d+1 ≤ p)
    (cells : ∀ i < d, ∀ n ≤ d, ((i+n+1 : ℕ) : K) * w i (h n) = 1)
    (zeros : ∀ i < d, U ≤ (w i).ker)
    (seed : ∀ n < d, ((n+1 : ℕ) : K) • T (h n) - h (n+1) ∈ V)
    (last : ((d+1 : ℕ) : K) • T (h d) - h (d+1) ∈ V ∨ e = 1 ∧ d = 6 ∧ k = 2)
    (rule : ResidualBandRankRule K d k e) : finrank K U + k ≤ finrank K V := by
  let u (n : ℕ) := (n.factorial : K)⁻¹
  let E (i : Fin (d+1)) := u i.val • h i.val
  have nz (n : ℕ) (hn : n ≤ d) : u n ≠ 0 := by
    apply inv_ne_zero
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (units _ (by omega) (by omega)) (ih (by omega))
  have sc (n : ℕ) (hn : n < d) : ((n+1 : ℕ) : K) * u (n+1) = u n := by
    unfold u
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (units _ (by omega) (by omega)), one_mul]
  refine virtual_origin_jump_of_band_rule ord U V inc T gap tri x E ?_ closedT closedC ?_ ?_ ?_ rule
  · intro a az ha
    change (∑ i, a i • E i) ∈ U at ha
    have check (i : Fin d) :
        (∑ j : Fin d, (a j.succ * u j.succ.val) / ((i.val+j.val+2 : ℕ) : K)) = 0 := by
      have z : w i.val (∑ j, a j • E j) = 0 := zeros _ i.isLt ha
      rw [Fin.sum_univ_succ, az, zero_smul, zero_add, map_sum] at z
      refine Eq.trans (Finset.sum_congr rfl ?_) z
      intro j _
      have cell := cells _ i.isLt j.succ.val (by omega)
      dsimp only [E]
      rw [show i.val+j.val+2 = i.val+j.succ.val+1 by rw [Fin.val_succ]; omega, smul_smul, map_smul,
        smul_eq_mul]
      exact (div_eq_iff (IsUnit.of_mul_eq_one _ cell).ne_zero).mpr (by
        rw [mul_assoc (a j.succ * _), mul_comm (w _ _), cell, mul_one])
    have tail := moments_detect_of_units units (d:=2) (by decide) (by omega)
      (fun (i j : Fin d) => by omega) _ check
    exact funext (Fin.cases az fun j => (mul_eq_zero.mp (tail j)).resolve_right (nz _ (by omega)))
  · intro i
    change ((i.val+1 : ℕ) : K) • u (i.val+1) • h (i.val+1) = x * (u i.val • h i.val)
    rw [smul_smul, sc _ i.isLt, clock, mul_smul_comm]
  · intro i
    have b := V.smul_mem (-u (i.val+1)) (seed _ i.isLt)
    rw [neg_smul, smul_sub, neg_sub, smul_smul, mul_comm (u _), sc _ i.isLt] at b
    change u (i.val+1) • h (i.val+1) - T (u i.val • h i.val) ∈ V
    rwa [map_smul]
  · rcases last with top | ⟨he, hd, hk⟩
    · left
      have b := V.smul_mem (u d) top
      rw [smul_sub, smul_comm, clock] at b
      change ((d+1 : ℕ) : K) • T (u d • h d) - x * (u d • h d) ∈ V
      rwa [map_smul, mul_smul_comm]
    · exact Or.inr ⟨he, hd, hk, fun n hn h7 => units _ hn (by omega)⟩

/-- The same monomial moment test applies in both directions. Rescale
the columns only after choosing the physical witnesses. -/
theorem paid_moment_jump (ord : Fin s ≃ Fin s)
    (U V : Submodule K F) (inc : U ≤ V) (T : F →ₗ[K] F) (gap : e ≤ 1)
    (tri : ∀ i (v : F), (∀ j, (ord j).val + e ≤ (ord i).val → v j = 0) → T v i = 0)
    (x : F) (h : ℕ → F) (clock : ∀ n, h (n+1) = x * h n)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (w : ℕ → F →ₗ[K] K)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0)
    (square : 2*d ≤ p) (edge : d+1 ≤ p)
    (cells : ∀ i < d, ∀ n ≤ d, ((i+n+1 : ℕ) : K) * w i (h n) = 1)
    (zeros : ∀ i < d, U ≤ (w i).ker)
    (seed : ∀ n < d, ((n+1 : ℕ) : K) • T (h n) - h (n+1) ∈ V)
    (last : ((d+1 : ℕ) : K) • T (h d) - h (d+1) ∈ V ∨ e = 1 ∧ d = 6 ∧ k = 2)
    (width : 2*k*(k-e) + k + e ≤ d+1) : finrank K U + k ≤ finrank K V := by
  exact paid_moment_jump_of_band_rule ord U V inc T gap tri x h clock closedT closedC w units square
    edge cells zeros seed last
    (fun P causal origin _ top => P.rank_of_telescope_width gap width causal origin top)

end RKResearch.Certified.Graded.Chronological
