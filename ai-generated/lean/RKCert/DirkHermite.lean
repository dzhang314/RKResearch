module

public import RKCert.TableauHermiteGain
public import RKCert.DirkNoStall

@[expose] public section

/-! # Inclusive prefix Hermite gain for ordinary lower-triangular tableaux

In contrast to strict causality, the new node at the last detecting row has
to be a root of the input. The counted observations then use double roots
at every observed node, including that last row. -/

namespace RKCert.Endpoint
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

variable [CharZero K]

/-- Two linear lifts of the same polynomial test. The first is in the nodal
subspace, the second detects all selected nodes. Their difference under
the causal map is paid in the space of genuine primitive defects. -/
theorem inclusive_nodal_lifts (c v : Fin s → K) (U Z : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : InclusiveCausal N)
    (hU : MaskInvariant c U) {r : ℕ} (hr : 0<r)
    (hcount : r≤(failedNodes c v U s).card)
    (hprim : ∀ P : K[X], P.natDegree+1≤2*r+1 →
      N (weightedEval c v P) - weightedEval c v (formalPrimitive P) ∈ Z) :
    ∃ L D : (Fin r → K) →ₗ[K] (Fin s → K),
      (∀ q, L q∈U) ∧ (∀ q, D q - N (L q) ∈ Z) ∧ (∀ q, D q∈U → q=0) := by
  obtain ⟨L,D,hL,hD,sep⟩ := exists_inclusive_hermite_family c v U N hN hU hr hcount
  refine ⟨L,D,hL,fun q => ?_,sep⟩
  obtain ⟨P,hp,e⟩ := hD q
  rw [e,add_sub_cancel_right]
  simpa only [neg_sub] using Z.neg_mem (hprim P hp)

theorem outgoing_inclusive_gain (c v : Fin s → K) (U Z : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : InclusiveCausal N)
    (hU : MaskInvariant c U) (hUZ : U≤Z) (hNU : ∀ w∈U, N w∈Z)
    (r : ℕ) (hcount : r≤(failedNodes c v U s).card)
    (hprim : ∀ P : K[X], P.natDegree+1≤2*r+1 →
      N (weightedEval c v P) - weightedEval c v (formalPrimitive P) ∈ Z) :
    Module.finrank K U+r≤Module.finrank K Z := by
  by_cases h : r=0
  · simpa [h] using Submodule.finrank_mono hUZ
  obtain ⟨L,D,hL,hDelta,hInd⟩ :=
    inclusive_nodal_lifts c v U Z N hN hU (Nat.pos_of_ne_zero h) hcount hprim
  exact finrank_add_of_independent_mod hUZ D (fun q => by
    simpa only [sub_add_cancel] using Z.add_mem (hDelta q) (hNU _ (hL q))) hInd

theorem incoming_inclusive_gain (c v : Fin s → K) (V U : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : InclusiveCausal N)
    (hU : MaskInvariant c U) (hVU : V≤U) (hNV : ∀ w∈V, N w∈U)
    (r : ℕ) (hcount : r≤(failedNodes c v U s).card)
    (hprim : ∀ P : K[X], P.natDegree+1≤2*r+1 →
      N (weightedEval c v P) - weightedEval c v (formalPrimitive P) ∈ U) :
    Module.finrank K V+r≤Module.finrank K U := by
  by_cases h : r=0
  · simpa [h] using Submodule.finrank_mono hVU
  obtain ⟨L,D,hL,hDelta,hInd⟩ :=
    inclusive_nodal_lifts c v U U N hN hU (Nat.pos_of_ne_zero h) hcount hprim
  exact finrank_add_of_independent_mod hVU L hL (fun q hq => hInd q (by
    simpa only [sub_add_cancel] using U.add_mem (hDelta q) (hNV _ hq)))

end
end RKCert.Endpoint

namespace RKCert.Paired
open RKCert.Endpoint
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] {s p : ℕ}
variable {A : Fin s → Fin s → K} {b : Vec K s}

omit [CharZero K] in
theorem inclusiveCausal_mat (ha : ∀ i j : Fin s, i.val<j.val → A i j=0) :
    InclusiveCausal (mat A) := by
  intro i x y h
  simp only [mat_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j ≤ i
  · rw [h j hji]
  · rw [ha i j (lt_of_not_ge hji),zero_mul,zero_mul]

theorem dirk_forward_invariant_outgoing (ha : ∀ i j : Fin s, i.val<j.val → A i j=0)
    (ho : HasTreeOrderAtLeast A b p) {j : ℕ} (hj : j+1≤p)
    (U : Submodule K (Vec K s)) (hUF : U≤zeroSpace A j)
    (hC : ∀ v∈U,diag (nodes A) v∈U) :
    Module.finrank K U+j/2≤Module.finrank K (zeroSpace A (j+1)) := by
  have hmask := maskInvariant_of_diag hC
  apply outgoing_inclusive_gain (nodes A) (1:Vec K s) U (zeroSpace A (j+1)) (mat A)
    (inclusiveCausal_mat ha) hmask (hUF.trans (zeroSpace_mono A (Nat.le_succ j)))
    (fun v hv => mat_zeroSpace_charZero A j (hUF hv))
  · have h1 := activeNonzero_card_of_treeOrder ho
    have h2 := Finset.card_le_card (activeNodes_detect ho hj hUF hmask)
    omega
  · intro P hP
    rw [show weightedEval (nodes A) (1:Vec K s) P=evalNodes A P by ext i; simp,
      show weightedEval (nodes A) (1:Vec K s) (formalPrimitive P)=evalNodes A (formalPrimitive P) by
          ext i; simp,formalPrimitive_eq_treePrimitive]
    exact primitive_defect A P (by omega)

theorem dirk_forward_invariant_incoming (ha : ∀ i j : Fin s, i.val<j.val → A i j=0)
    (ho : HasTreeOrderAtLeast A b p) {j : ℕ} (hj : j+1≤p)
    (hC : ∀ v∈zeroSpace A j,diag (nodes A) v∈zeroSpace A j) :
    Module.finrank K (zeroSpace A (j-1))+(j-1)/2≤Module.finrank K (zeroSpace A j) := by
  cases j with
  | zero => simp
  | succ j =>
    have hmask := maskInvariant_of_diag hC
    apply incoming_inclusive_gain (nodes A) (1:Vec K s) (zeroSpace A j) (zeroSpace A (j+1)) (mat A)
      (inclusiveCausal_mat ha) hmask (zeroSpace_mono A (Nat.le_succ j)) (fun v hv => mat_zeroSpace_charZero A j hv)
    · have h1 := activeNonzero_card_of_treeOrder ho
      have h2 := Finset.card_le_card (activeNodes_detect ho hj (le_refl (zeroSpace A (j+1))) hmask)
      omega
    · intro P hP
      rw [show weightedEval (nodes A) (1:Vec K s) P=evalNodes A P by ext i; simp,
        show weightedEval (nodes A) (1:Vec K s) (formalPrimitive P)=evalNodes A (formalPrimitive P) by
            ext i; simp,formalPrimitive_eq_treePrimitive]
      exact primitive_defect A P (by omega)

end RKCert.Paired
