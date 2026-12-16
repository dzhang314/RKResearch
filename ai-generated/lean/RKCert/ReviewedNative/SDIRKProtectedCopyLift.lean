module

public import RKCert.ReviewedNative.SDIRKCopiedCohorts
public import RKCert.ReviewedNative.NewtonTailConstruction
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Literal copied rows in the paid reflected lift

The copied protected rows are constructed before the Newton correction.
The suffix correction cannot change them; the resulting tableau meets
the existing literal folded-order interface. -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail CausalStageMerge NewtonTail
open scoped Matrix FiniteRootedTree

variable {σ ι ρ η K : Type*} [Field K] [Fintype ι] [Fintype ρ] [Fintype η]
    [DecidableEq ι] [DecidableEq ρ] [DecidableEq η]
    {A : Matrix ι ι K} {b : ι → K} {x : σ → K} {grade p q a : ℕ}

/-- Delete the virtual rows, sending each of their columns to its old
physical donor. The old, prepared/fresh and pivot rows remain. -/
def protectedCopyQuotient (d : ρ → ι) :
    ι ⊕ ((ρ ⊕ η) ⊕ Fin a) → ι ⊕ (η ⊕ Fin a)
  | .inl i => .inl i
  | .inr (.inl (.inl i)) => .inl (d i)
  | .inr (.inl (.inr i)) => .inr (.inl i)
  | .inr (.inr i) => .inr (.inr i)

/-- The retained coordinates in the raw lifted tableau. -/
def protectedCopyKeep :
    ι ⊕ (η ⊕ Fin a) → ι ⊕ ((ρ ⊕ η) ⊕ Fin a)
  | .inl i => .inl i
  | .inr (.inl i) => .inr (.inl (.inr i))
  | .inr (.inr i) => .inr (.inr i)

/-- The shared paid copy lift also keeps the prescribed fresh-to-old feed
on each fresh row that does not tap the deleted copies. Its contribution
from deleted columns is then exactly zero. -/
theorem StageCohort.exists_paidReflectedCopyLift_withFreshFeed
    (C : StageCohort A x grade) (select : ρ → σ) (height : q+2 ≤ grade)
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0)
    (split : p ≤ 2*(q+1)+2) (range : p ≤ (q+1)+a+1)
    (D : Matrix (Fin (q+1)) ι K) (decode : IsDecoder A q D)
    (γ : K) (paid : γ ≠ 0) (adiag : ∀ i, A i i = γ)
    (w c : (ρ ⊕ η) ⊕ Fin a → K)
    (knots : c ∘ Sum.inr = reflectedSite γ)
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (clockCopy : ∀ i, c (Sum.inl (Sum.inl i)) = x (select i))
    (E : Matrix (ρ ⊕ η) (ρ ⊕ η) K) (ediag : ∀ i, E i i = 0)
    (ecopy : ∀ i : ρ, ∀ j, E (Sum.inl i) j = 0) (Uf : Matrix η ι K)
    (prescribed : ∀ (t : FiniteRootedTree), (t.order : ℕ) ≤ q+1 → ∀ i : η,
      (Uf *ᵥ normalized A t) i +
        ((γ • 1 + E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1))) (Sum.inr i) =
      (1 / (t.order : K)) * c (Sum.inl (Sum.inr i))^(t.order : ℕ)) :
    ∃ (U : Matrix ((ρ ⊕ η) ⊕ Fin a) ι K)
      (B : Matrix ((ρ ⊕ η) ⊕ Fin a) ((ρ ⊕ η) ⊕ Fin a) K),
      let T := tableau A U B
      let π := protectedCopyQuotient (η:=η) (a:=a) (C.stage ∘ select)
      let keep := protectedCopyKeep (ι:=ι) (ρ:=ρ) (η:=η) (a:=a)
      let M := foldedMatrix π keep T
      (∀ i j, M (Sum.inl i) (Sum.inl j) = A i j) ∧
      (∀ i j, M (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ (i j : η), M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) =
        (γ • 1 + E) (Sum.inr i) (Sum.inr j)) ∧
      (∀ (i : η) (j : Fin a), M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0) ∧
      (∀ (i j : Fin a), j < i → M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0) ∧
      (∀ i, M i i = γ) ∧
      (∀ i : η, (∀ k : ρ, E (Sum.inr i) (Sum.inl k) = 0) →
        ∀ j : ι, M (Sum.inr (Sum.inl i)) (Sum.inl j) = Uf i j) ∧
      tail (clocks T) = c ∧ Respects T π keep ∧
      (∀ p', HasOrder p' T (Sum.elim 0 w) ↔ HasOrder p' M (foldedWeights π (Sum.elim 0 w))) ∧
      HasOrder p M (foldedWeights π (Sum.elim 0 w)) := by
  let d := C.stage ∘ select
  let Uc := copiedStrictFeed A γ d
  let Uhead : Matrix (ρ ⊕ η) ι K := fun i => Sum.elim Uc Uf i
  let ch : ρ ⊕ η → K := c ∘ Sum.inl
  have hclock (i : ρ) : ch (Sum.inl i) = x (select i) := clockCopy i
  have early (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) :
      Uhead *ᵥ normalized A t + (γ • 1 + E) *ᵥ (ch^((t.order : ℕ)-1)) =
        ((1/(t.order : K)) : K) • ch^(t.order : ℕ) := by
    funext i
    cases i with
    | inl i =>
      have copy := congrFun
        (C.copiedStrictFeed_hits_column select γ height
          (fun k pos hk => den k pos (by omega : k ≤ p)) t ht) i
      have Ez : (E *ᵥ (ch^((t.order : ℕ)-1))) (Sum.inl i) = 0 := by
        simp [Matrix.mulVec, dotProduct, ecopy]
      change (Uc *ᵥ normalized A t) i +
          ((γ • 1 + E) *ᵥ (ch^((t.order : ℕ)-1))) (Sum.inl i) =
        (1/(t.order : K))*ch (Sum.inl i)^(t.order : ℕ)
      rw [Matrix.add_mulVec, Pi.add_apply, Ez, add_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,hclock]
      simpa [Uc,d,Matrix.smul_mulVec,Matrix.one_mulVec] using copy
    | inr i => exact prescribed t ht i
  obtain ⟨U,B,keepU,keepB,zeroB,reverseB,diag,clock,order⟩ :=
    exists_reflected_newton_tail_of_paid_casts hold width den split range D decode γ paid w c knots
      nonzero quad E ediag Uhead early
  let T := tableau A U B
  let π := protectedCopyQuotient (η:=η) (a:=a) d
  let keep := protectedCopyKeep (ι:=ι) (ρ:=ρ) (η:=η) (a:=a)
  let Λ : Matrix (ι ⊕ ((ρ ⊕ η) ⊕ Fin a)) (ι ⊕ ((ρ ⊕ η) ⊕ Fin a)) K :=
    Matrix.diagonal (fun _ => γ)
  have keepπ (j : ι ⊕ (η ⊕ Fin a)) : π (keep j) = j := by
    rcases j with (j | j | j) <;> rfl
  have copyB (i : ρ) (j : (ρ ⊕ η) ⊕ Fin a) :
      B (Sum.inl (Sum.inl i)) j = if Sum.inl (Sum.inl i) = j then γ else 0 := by
    cases j with
    | inl j =>
      rw [keepB, Matrix.add_apply, ecopy, add_zero]
      simp [Matrix.smul_apply,Matrix.one_apply]
    | inr j => simp [zeroB]
  have copyrow (i : ρ) (j : ι ⊕ ((ρ ⊕ η) ⊕ Fin a)) :
      (T-Λ) (Sum.inr (Sum.inl (Sum.inl i))) j = (T-Λ) (Sum.inl (d i)) j := by
    cases j with
    | inl j =>
      change U (Sum.inl (Sum.inl i)) j - Λ (Sum.inr (Sum.inl (Sum.inl i))) (Sum.inl j) =
        A (d i) j - Λ (Sum.inl (d i)) (Sum.inl j)
      rw [keepU]
      change copiedStrictFeed A γ d i j - Λ (Sum.inr (Sum.inl (Sum.inl i))) (Sum.inl j) =
        A (d i) j - Λ (Sum.inl (d i)) (Sum.inl j)
      simp [Λ,copiedStrictFeed,Matrix.diagonal_apply,Pi.single_apply,eq_comm]
    | inr j =>
      change B (Sum.inl (Sum.inl i)) j - Λ (Sum.inr (Sum.inl (Sum.inl i))) (Sum.inr j) =
        0 - Λ (Sum.inl (d i)) (Sum.inr j)
      rw [copyB]
      simp [Λ,Matrix.diagonal_apply]
  have allrows (i j : ι ⊕ ((ρ ⊕ η) ⊕ Fin a)) : (T-Λ) i j = (T-Λ) (keep (π i)) j := by
    rcases i with (i | ((i | i) | i))
    · rfl
    · exact copyrow i j
    · rfl
    · rfl
  have respects : Respects T π keep := by
    have hf := respects_literal (T-Λ) γ π keep keepπ allrows
    change Respects (T-Λ+Λ) π keep at hf
    simpa only [sub_add_cancel] using hf
  let M := foldedMatrix π keep T
  have old (i j : ι) : M (Sum.inl i) (Sum.inl j) = A i j := by
    unfold M foldedMatrix fiber
    rw [Finset.sum_filter]
    simp [Fintype.sum_sum_type, π, keep, T, tableau, protectedCopyQuotient, protectedCopyKeep]
  have single (j : η ⊕ Fin a) (k : ι ⊕ ((ρ ⊕ η) ⊕ Fin a)) :
      π k = Sum.inr j ↔ k = keep (Sum.inr j) := by
    rcases k with (k | ((k | k) | k)) <;> rcases j with (j | j) <;>
      simp [π,keep,protectedCopyQuotient,protectedCopyKeep]
  have new (i : ι ⊕ (η ⊕ Fin a)) (j : η ⊕ Fin a) :
      M i (Sum.inr j) = T (keep i) (keep (Sum.inr j)) := by
    unfold M foldedMatrix fiber
    apply Finset.sum_eq_single (keep (Sum.inr j))
    · intro k hk hne
      exact (hne ((single j k).mp (Finset.mem_filter.mp hk).2)).elim
    · intro hno
      exact (hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,keepπ _⟩)).elim
  have zero (i : ι) (j : η ⊕ Fin a) : M (Sum.inl i) (Sum.inr j) = 0 := by
    rw [new]
    rcases j with (j | j) <;> rfl
  have newDiag (i : ι ⊕ (η ⊕ Fin a)) : M i i = γ := by
    rcases i with (i | i | i)
    · exact (old i i).trans (adiag i)
    · rw [new]
      exact diag (Sum.inl (Sum.inr i))
    · rw [new]
      exact diag (Sum.inr i)
  have freshFeed (i : η) (no : ∀ k : ρ, E (Sum.inr i) (Sum.inl k) = 0)
      (j : ι) : M (Sum.inr (Sum.inl i)) (Sum.inl j) = Uf i j := by
    have u (j : ι) : U (Sum.inl (Sum.inr i)) j = Uf i j := keepU (Sum.inr i) j
    have dead (k : ρ) : B (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl k)) = 0 := by
      rw [keepB, Matrix.add_apply,no,add_zero]
      simp [Matrix.smul_apply]
    unfold M foldedMatrix fiber
    rw [Finset.sum_filter]
    simp [Fintype.sum_sum_type,π,keep,T,tableau,protectedCopyQuotient,protectedCopyKeep,u,dead]
  refine ⟨U,B,old,zero,?_,?_,?_,newDiag,freshFeed,clock,respects,
    fun k => hasOrder_iff_folded respects _ k,?_⟩
  · intro i j
    exact (new (Sum.inr (Sum.inl i)) (Sum.inl j)).trans (keepB (Sum.inr i) (Sum.inr j))
  · intro i j
    exact (new (Sum.inr (Sum.inl i)) (Sum.inr j)).trans (zeroB (Sum.inr i) j)
  · intro i j h
    exact (new (Sum.inr (Sum.inr i)) (Sum.inr j)).trans (reverseB i j h)
  exact (hasOrder_iff_folded respects _ _).mp order

/-- The paid reflected lift accepts actual literal copies from a marked
old cohort. Their input feed and full post-correction strict-row identity
are consequences, neither additional low-action nor fold premises. The
retained coordinate type has precisely the genuinely fresh head and the
fixed pivots in addition to the old stage coordinates. -/
theorem StageCohort.exists_paidReflectedCopyLift
    (C : StageCohort A x grade) (select : ρ → σ) (height : q+2 ≤ grade)
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0)
    (split : p ≤ 2*(q+1)+2) (range : p ≤ (q+1)+a+1)
    (D : Matrix (Fin (q+1)) ι K) (decode : IsDecoder A q D)
    (γ : K) (paid : γ ≠ 0) (adiag : ∀ i, A i i = γ)
    (w c : (ρ ⊕ η) ⊕ Fin a → K)
    (knots : c ∘ Sum.inr = reflectedSite γ)
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (clockCopy : ∀ i, c (Sum.inl (Sum.inl i)) = x (select i))
    (E : Matrix (ρ ⊕ η) (ρ ⊕ η) K) (ediag : ∀ i, E i i = 0)
    (ecopy : ∀ i : ρ, ∀ j, E (Sum.inl i) j = 0) (Uf : Matrix η ι K)
    (prescribed : ∀ (t : FiniteRootedTree), (t.order : ℕ) ≤ q+1 → ∀ i : η,
      (Uf *ᵥ normalized A t) i +
        ((γ • 1 + E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1))) (Sum.inr i) =
      (1 / (t.order : K)) * c (Sum.inl (Sum.inr i))^(t.order : ℕ)) :
    ∃ (U : Matrix ((ρ ⊕ η) ⊕ Fin a) ι K)
      (B : Matrix ((ρ ⊕ η) ⊕ Fin a) ((ρ ⊕ η) ⊕ Fin a) K),
      let T := tableau A U B
      let π := protectedCopyQuotient (η:=η) (a:=a) (C.stage ∘ select)
      let keep := protectedCopyKeep (ι:=ι) (ρ:=ρ) (η:=η) (a:=a)
      let M := foldedMatrix π keep T
      (∀ i j, M (Sum.inl i) (Sum.inl j) = A i j) ∧
      (∀ i j, M (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ (i j : η), M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) =
        (γ • 1 + E) (Sum.inr i) (Sum.inr j)) ∧
      (∀ (i : η) (j : Fin a), M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0) ∧
      (∀ (i j : Fin a), j < i → M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0) ∧
      (∀ i, M i i = γ) ∧
      tail (clocks T) = c ∧ Respects T π keep ∧
      (∀ p', HasOrder p' T (Sum.elim 0 w) ↔ HasOrder p' M (foldedWeights π (Sum.elim 0 w))) ∧
      HasOrder p M (foldedWeights π (Sum.elim 0 w)) := by
  obtain ⟨U,B,old,zero,fresh,noPivot,reverse,diag,_,clock,respects,orderIff,order⟩ :=
    C.exists_paidReflectedCopyLift_withFreshFeed select height hold width den split range D decode
      γ paid adiag w c knots nonzero quad clockCopy E ediag ecopy Uf prescribed
  exact ⟨U,B,old,zero,fresh,noPivot,reverse,diag,clock,respects,orderIff,order⟩

/-- Lay out retained rows chronologically, reversing only the internally
reverse-indexed reflected pivots. No physical coordinate is introduced. -/
def protectedChronologicalEquiv (old fresh a : ℕ) :
    (Fin old ⊕ (Fin fresh ⊕ Fin a)) ≃ Fin (old+(fresh+a)) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
    finSumFinEquiv)).trans finSumFinEquiv

/-- The block receipts of the actual copy fold give a chronological
lower triangular tableau of the exact retained width, with its given
diagonal and all of its ordinary order predicates unchanged. -/
theorem protectedFolded_chronological {old fresh a : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin old ⊕ (Fin fresh ⊕ Fin a)) (Fin old ⊕ (Fin fresh ⊕ Fin a)) R)
    (v : Fin old ⊕ (Fin fresh ⊕ Fin a) → R) (γ : R)
    (hOld : ∀ (i j : Fin old), i < j → M (Sum.inl i) (Sum.inl j) = 0)
    (hOldTail : ∀ (i : Fin old) j, M (Sum.inl i) (Sum.inr j) = 0)
    (hFresh : ∀ (i j : Fin fresh), i < j → M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0)
    (hFreshPivot : ∀ (i : Fin fresh) (j : Fin a), M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0)
    (hPivot : ∀ (i j : Fin a), j < i → M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0)
    (diag : ∀ i, M i i = γ) :
    let e := protectedChronologicalEquiv old fresh a
    let A' := shifted e M
    A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧
      (∀ p, HasOrder p A' (v ∘ e.symm) ↔ HasOrder p M v) := by
  dsimp only
  let e := protectedChronologicalEquiv old fresh a
  have layoutOld (i : Fin old) : (e (Sum.inl i)).val = i.val := by
    simp [e,protectedChronologicalEquiv,finSumFinEquiv_apply_left]
  have layoutFresh (i : Fin fresh) : (e (Sum.inr (Sum.inl i))).val = old+i.val := by
    simp [e,protectedChronologicalEquiv,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  have layoutPivot (i : Fin a) :
      (e (Sum.inr (Sum.inr i))).val = old+fresh+(a-(i.val+1)) := by
    simp [e,protectedChronologicalEquiv,finSumFinEquiv_apply_right,Nat.add_assoc]
  refine ⟨?_, fun i => diag (e.symm i), fun k => order_shifted e M v k⟩
  change ∀ ⦃i j⦄, i < j → shifted e M i j = 0
  intro i j h
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  have hv : (e i).val < (e j).val := h
  change M (e.symm (e i)) (e.symm (e j)) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases i with (i | i | i) <;> rcases j with (j | j | j)
  · exact hOld i j (by change i.val < j.val; simpa only [layoutOld] using hv)
  · exact hOldTail i _
  · exact hOldTail i _
  · have := j.isLt
    simp only [layoutFresh,layoutOld] at hv
    omega
  · apply hFresh
    simp only [layoutFresh] at hv
    omega
  · exact hFreshPivot i j
  · have := j.isLt
    simp only [layoutPivot,layoutOld] at hv
    omega
  · have := j.isLt
    simp only [layoutPivot,layoutFresh] at hv
    omega
  · apply hPivot
    have := i.isLt
    have := j.isLt
    simp only [layoutPivot] at hv
    omega

end RKResearch.Certified.SDIRKReusableCohorts
