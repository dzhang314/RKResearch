module
public import SDIRKSevenSingularGhostEndpoint
public import SDIRKSevenVisibleGhostEndpoint
public import SDIRKSevenHiddenAAActual

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open RKResearch.Certified.MixedResidue RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem actual_any_ghost_cubic_hidden_and_nonsingular_of_replays
    (s : SingularGhostAllReplays) (g : VisibleGhostExactReplays)
    (mix : allPassed=true) (rep : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (ghost : 0<(ghostSet b).card) :
    zeroSpace A 3≤ghostSpace b ∧ arithmeticKappa (frontFirstGap γ A)≠0 := by
  have inv := actual_weighted_seed_zero_of_ghost_of_replays g mix rep ho ha hd hγ ghost
  have b0 := actual_first_weight_zero_of_ghost_of_replays g mix rep ho ha hd hγ ghost
  have kn := no_actual_singular_ghost_of_replays s ho ha hd hγ inv b0
  exact ⟨actual_cubic_hidden_of_seed_invisible_kappa_ne ho ha hd hγ inv kn,kn⟩

/-- With a genuine zero weight, only the at-most-four-live-label
fully hidden cubic chart remains; no assumption about repeated
physical clocks appears in the deduction. -/
theorem actual_ghost_at_most_four_live_labels_of_replays
    (s : SingularGhostAllReplays) (g : VisibleGhostExactReplays)
    (mix : allPassed=true) (rep : repeatPassed=true)
    (hZG : HiddenSimpleReplays) (r : HiddenASpectralWitness) (hAA : hiddenASpectralPassed r=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (ghost : 0<(ghostSet b).card) :
    (zeroSpace A 3≤ghostSpace b) ∧ ∃ T : Finset K,
      T.card≤4 ∧ (∀ i : Fin 8,b i≠0 → nodes A i∈T) := by
  classical
  obtain ⟨hid,_⟩ := actual_any_ghost_cubic_hidden_and_nonsingular_of_replays s g mix rep ho ha hd hγ ghost
  let T := ((Finset.univ:Finset (Fin 8)).filter (fun j=>b j≠0)).image (nodes A)
  have back (x : K) (h : x∈T) : ∃ i : Fin 8,b i≠0 ∧ nodes A i=x := by
    obtain ⟨i,hi,zi⟩ := Finset.mem_image.mp h
    exact ⟨i,(Finset.mem_filter.mp hi).2,zi⟩
  have no (h : 5≤T.card) : False :=
    no_actual_five_clock_hidden_of_replays hZG r hAA ho ha hd hγ h back hid
  have c : T.card≤4 := by
    by_contra h
    exact no (by omega)
  exact ⟨hid,T,c,fun i hi=>Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩⟩

#print axioms actual_any_ghost_cubic_hidden_and_nonsingular_of_replays
#print axioms actual_ghost_at_most_four_live_labels_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
