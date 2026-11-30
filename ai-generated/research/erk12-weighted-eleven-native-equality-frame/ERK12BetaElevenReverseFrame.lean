module
public import ERK12BetaElevenReverseRoom

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch FiniteRootedTree Reverse Module
open scoped Matrix FiniteRootedTree
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {r : ℕ}

/-- Exact actual room at weighted equality. These are two native
geometrical alternatives, not detector- or clock-distinctness assumptions. -/
structure BetaOneElevenWidthSixteenFrame
    (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16→K) : Prop where
  pure : finrank K (zeroSpace T 5)=5
  numerical : finrank K (treeSpace T 5)=11
  last : LastActive w (Fin.last 15)
  marked : betaSeed T w 1 0=0 → reflectedClock T (Fin.last 15)=0 ∧
    betaBack T w 1 4=annih (treeSpace T 5 ⊔ K∙coordinate (K:=K) (Fin.last 15))
  unmarked : betaSeed T w 1 0≠0 → reflectedClock T (Fin.last 15)≠0 ∧
    betaBack T w 1 4=annih (treeSpace T 5)

theorem beta_one_eleven_width_sixteen_frame
    {T : Matrix (Fin 16) (Fin 16) K} {w : Fin 16→K}
    (ha : ∀ i j,i≤j→T i j=0) (ho : HasBetaOrder 1 r T w) (paid : 11≤r) :
    BetaOneElevenWidthSixteenFrame T w := by
  have low : 11≤finrank K (treeSpace T 5) :=
    (beta_five_forward_rank (0:Fin 2) ha ho (by omega)).2
  have mid : finrank K (treeSpace T 5)+5≤11+5 :=
    beta_one_eleven_grade_five_room ha ho paid
  have high : finrank K (treeSpace T 5)≤11 := Nat.le_of_add_le_add_right mid
  have nr : finrank K (treeSpace T 5)=11 := le_antisymm high low
  have f : finrank K (zeroSpace T 5)=5 := by
    have sep := beta_five_coeff_sep (0:Fin 2) ha ho (by omega)
    have e : finrank K (treeSpace T 5)=6+finrank K (zeroSpace T 5) := by
      rw [characteristic_zero_treeSpace]
      exact rank_coeff_sup_of_separated (zeroSpace T 5) sep
    exact Nat.add_left_cancel (e.symm.trans nr)
  have live : w (Fin.last 15)≠0 := by
    intro bad
    let len : 15≤16 := by decide
    have tail (i : Fin 16) (late : (15:ℕ)≤(i:ℕ)) : w i=0 := by
      have e : i=Fin.last 15 := Fin.ext (by change (i:ℕ)=15;have :=i.isLt;omega)
      rwa [e]
    exact (by decide : ¬(16≤15)) (beta_one_eleven_at_least_sixteen (s:=14)
      (prefix_strict_lower ha len) (prefix_hasBeta_of_suffix_zero ha ho len tail) paid)
  have L : LastActive w (Fin.last 15) :=
    ⟨live,fun i hi => ((not_lt_of_ge (Fin.le_last i)) hi).elim⟩
  have rb : finrank K (betaBack T w 1 0)+4≤finrank K (betaBack T w 1 4) :=
    weightedBack_rank ha ho 4 (by omega)
  have inc : betaBack T w 1 4≤annih (treeSpace T 5) :=
    weightedBack_annih ho 5 4 (by omega)
  refine ⟨f,nr,L,?_,?_⟩
  · intro z
    have endp := weighted_last_endpoint ha L z
    let V := treeSpace T 5 ⊔ K∙coordinate (K:=K) (Fin.last 15)
    have vr : finrank K V=12 := by
      rw [Submodule.finrank_sup_span_singleton (beta_one_endpoint_out_five ha ho paid
        (Fin.last 15) L.live endp),nr]
    have bd : finrank K (annih V)=4 := by
      have h := finrank_annih V
      rw [Fintype.card_fin,vr] at h;omega
    have am : betaBack T w 1 4≤annih V := by
      change _≤annih (treeSpace T 5 ⊔ K∙coordinate (K:=K) (Fin.last 15))
      rw [annih_sup_coordinate]
      intro u hu
      exact mem_zeroAt.mpr ⟨inc hu,mem_tailZero.mp (weightedBack_tail (m:=1) ha L endp 4 hu) _ le_rfl⟩
    refine ⟨endp,Submodule.eq_of_le_of_finrank_le am ?_⟩
    rw [bd]
    exact (show 4≤finrank K (betaBack T w 1 0)+4 from by omega).trans rb
  · intro z
    have nz : finrank K (betaBack T w 1 0)=1 := finrank_span_singleton z
    have bd : finrank K (annih (treeSpace T 5))=5 := by
      have h := finrank_annih (treeSpace T 5)
      rw [Fintype.card_fin,nr] at h;omega
    have full : betaBack T w 1 4=annih (treeSpace T 5) := by
      apply Submodule.eq_of_le_of_finrank_le inc
      rw [bd]
      have lower := rb
      rw [nz] at lower
      exact lower
    refine ⟨?_,full⟩
    intro endp
    apply beta_one_endpoint_out_five ha ho paid (Fin.last 15) L.live endp
    apply coordinate_mem_of_annih_zero
    intro row hr
    rw [←full] at hr
    exact mem_tailZero.mp (weightedBack_tail (m:=1) ha L endp 4 hr) _ le_rfl

#print axioms beta_one_eleven_width_sixteen_frame

end
end RKResearch.Certified.Graded.WeightedNative
end
