module

public import RKCert.ReviewedNative.SDIRKProtectedCopyLift
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # One protected fresh head enters the paid reflected lift -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail NewtonTail CausalStageMerge
open scoped Matrix

section Prefix

variable {σ I J Z K : Type*} [Fintype I] [Fintype J] [Fintype Z] [Field K]
    {x : σ → K} {grade : ℕ}

/-- Relabel the genuine preserved prefix inside a larger tableau, while
keeping the exact physical position, clock and local rooted grade. -/
def StageCohort.on_closedPrefix
    {P : Matrix I I K} {M : Matrix J J K} (C : StageCohort P x grade)
    (e : I ⊕ Z ≃ J)
    (same : ∀ i j, M (e (Sum.inl i)) (e (Sum.inl j)) = P i j)
    (closed : ∀ i j, M (e (Sum.inl i)) (e (Sum.inr j)) = 0) :
    StageCohort M x grade := by
  let U : Matrix Z I K := fun i j => M (e (Sum.inr i)) (e (Sum.inl j))
  let B : Matrix Z Z K := fun i j => M (e (Sum.inr i)) (e (Sum.inr j))
  have reassemble : shifted e (tableau P U B) = M := by
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    change tableau P U B (e.symm (e i)) (e.symm (e j)) = M (e i) (e j)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with (i | i) <;> rcases j with (j | j)
    · exact (same i j).symm
    · exact (closed i j).symm
    · rfl
    · rfl
  let C₀ := C.append U B
  have clk : clocks (shifted e (tableau P U B)) = clocks (tableau P U B) ∘ e.symm :=
    action_shifted e (tableau P U B) 1
  refine ⟨C₀.stage.trans e.toEmbedding,?_,?_⟩
  · intro i
    rw [← reassemble]
    change clocks (shifted e (tableau P U B)) (e (C₀.stage i)) = x i
    have h := congrFun clk (e (C₀.stage i))
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,C₀.clock_eq] using h
  · intro i
    rw [← reassemble]
    exact (pure_shifted_iff (tableau P U B) e (e (C₀.stage i)) grade).mpr (by
      rw [Equiv.symm_apply_apply]
      exact C₀.pureAt i)

end Prefix

/-- A paid reflected lift with a genuinely realized fresh prefix.
Its own correct clocks and low rooted values certify its protected
action; afterward the exact folded closed prefix carries its marked
high cohort into the chronological result. This is common to steady,
prepared, and startup heads. -/
theorem StageCohort.exists_paidReflectedHeadLift
    {σ τ ρ K : Type*} [Field K] [Fintype ρ] [DecidableEq ρ]
    {old fresh p q a copyGrade highGrade : ℕ} {A : Matrix (Fin old) (Fin old) K}
    {b : Fin old → K} {z : σ → K} {yBorn : τ → K}
    (copy : StageCohort A z copyGrade) (select : ρ → σ) (height : q+2 ≤ copyGrade)
    {Uf : Matrix (Fin fresh) (Fin old) K} {F : Matrix (Fin fresh) (Fin fresh) K}
    (born : StageCohort (tableau A Uf F) yBorn highGrade)
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0)
    (split : p ≤ 2*(q+1)+2) (range : p ≤ (q+1)+a+1)
    (D : Matrix (Fin (q+1)) (Fin old) K) (decode : IsDecoder A q D)
    (γ : K) (paid : γ ≠ 0) (oldLower : A.IsLowerTriangular) (oldDiag : ∀ i, A i i = γ)
    (freshLower : F.IsLowerTriangular) (freshDiag : ∀ i, F i i = γ)
    (w c : (ρ ⊕ Fin fresh) ⊕ Fin a → K)
    (knots : c ∘ Sum.inr = reflectedSite γ) (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (clockCopy : ∀ i, c (Sum.inl (Sum.inl i)) = z (select i))
    (headReceipt : ∀ i : Fin fresh, clocks (tableau A Uf F) (Sum.inr i) =
      c (Sum.inl (Sum.inr i)) ∧ PureAt (tableau A Uf F) (Sum.inr i) (q+2)) :
    ∃ (A' : Matrix (Fin (old+(fresh+a))) (Fin (old+(fresh+a))) K)
      (b' : Fin (old+(fresh+a)) → K) (C' : StageCohort A' yBorn highGrade),
      A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧ HasOrder p A' b' ∧
      (∀ i j : Fin old, A' (i.castAdd (fresh+a)) (j.castAdd (fresh+a)) = A i j) ∧
      (∀ (i : Fin old) (j : Fin (fresh+a)), A' (i.castAdd (fresh+a)) (j.natAdd old) = 0) ∧
      ∀ i, C'.stage i = protectedChronologicalEquiv old fresh a
        (Equiv.sumAssoc (Fin old) (Fin fresh) (Fin a) (Sum.inl (born.stage i))) := by
  let P := tableau A Uf F
  let y : Fin fresh → K := fun i => c (Sum.inl (Sum.inr i))
  let all : StageCohort P y (q+2) :=
    ⟨⟨Sum.inr,Sum.inr_injective⟩,fun i => (headReceipt i).1,fun i => (headReceipt i).2⟩
  have low (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) :
      Uf *ᵥ normalized A t + F *ᵥ (y^((t.order : ℕ)-1)) =
        ((1/(t.order : K)) : K) • y^(t.order : ℕ) := by
    have action : tail (P *ᵥ normalized P t) = ((1/(t.order : K)) : K) • y^(t.order : ℕ) := by
      funext i
      have col := congrFun (all.copiedStrictFeed_hits_column id (0 : K) le_rfl
        (fun k pos bound => den k pos (by omega)) t ht) i
      simpa [P,all,copiedStrictFeed,tail,Matrix.mulVec] using col
    have pure : tail (normalized P t) = y^((t.order : ℕ)-1) := by
      funext i
      have h := (headReceipt i).2 t (by omega)
      rw [(headReceipt i).1] at h
      exact h
    unfold P at action
    rw [tail_action_of_field,head_normalized_of_field,pure] at action
    exact action
  let E : Matrix (ρ ⊕ Fin fresh) (ρ ⊕ Fin fresh) K :=
    Matrix.fromBlocks 0 0 0 (F-(γ • 1))
  have ediag (i : ρ ⊕ Fin fresh) : E i i = 0 := by
    rcases i with (i | i)
    · rfl
    · change F i i - (γ • (1 : Matrix (Fin fresh) (Fin fresh) K)) i i = 0
      simp [freshDiag,Matrix.smul_apply]
  have ecopy (i : ρ) (j : ρ ⊕ Fin fresh) : E (Sum.inl i) j = 0 := by
    cases j <;> rfl
  have freshB (i j : Fin fresh) : (γ • 1 + E) (Sum.inr i) (Sum.inr j) = F i j := by
    have one :
        (γ • (1 : Matrix (ρ ⊕ Fin fresh) (ρ ⊕ Fin fresh) K)) (Sum.inr i) (Sum.inr j) =
          (γ • (1 : Matrix (Fin fresh) (Fin fresh) K)) i j := by
      simp [Matrix.smul_apply,Matrix.one_apply]
    change (γ • (1 : Matrix (ρ ⊕ Fin fresh) (ρ ⊕ Fin fresh) K)) (Sum.inr i) (Sum.inr j) +
      (F-(γ • 1)) i j = F i j
    rw [one,Matrix.sub_apply,← add_sub_assoc,add_comm,add_sub_cancel_right]
  have noCopy (i : Fin fresh) (j : ρ) : (γ • 1 + E) (Sum.inr i) (Sum.inl j) = 0 := by
    have h : (Sum.inr i : ρ ⊕ Fin fresh) ≠ Sum.inl j := Sum.inr_ne_inl
    change (γ • (1 : Matrix (ρ ⊕ Fin fresh) (ρ ⊕ Fin fresh) K)) (Sum.inr i) (Sum.inl j) + 0 = 0
    simp [Matrix.smul_apply,Matrix.one_apply_ne h]
  have feed (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) (i : Fin fresh) :
      (Uf *ᵥ normalized A t) i +
        ((γ • 1+E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1))) (Sum.inr i) =
      (1/(t.order : K)) * c (Sum.inl (Sum.inr i))^(t.order : ℕ) := by
    have sub : ((γ • 1+E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1))) (Sum.inr i) =
        (F *ᵥ (y^((t.order : ℕ)-1))) i := by
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,noCopy,freshB,Pi.pow_apply,
        Function.comp_apply,zero_mul,Finset.sum_const_zero,zero_add,y]
    rw [sub]
    exact congrFun (low t ht) i
  obtain ⟨U,B,keepOld,oldZero,keepFresh,noPivot,reverse,diagM,keepFeed,_,_,_,hM⟩ :=
    copy.exists_paidReflectedCopyLift_withFreshFeed select height hold width den split range
      D decode γ paid oldDiag w c knots nonzero quad clockCopy E ediag ecopy Uf feed
  let T := tableau A U B
  let π := protectedCopyQuotient (η:=Fin fresh) (a:=a) (copy.stage ∘ select)
  let keep := protectedCopyKeep (ι:=Fin old) (ρ:=ρ) (η:=Fin fresh) (a:=a)
  let M := foldedMatrix π keep T
  let v := foldedWeights π (Sum.elim 0 w)
  have freshF (i j : Fin fresh) : M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = F i j :=
    (keepFresh i j).trans (freshB i j)
  let e := protectedChronologicalEquiv old fresh a
  obtain ⟨lowerOut,diagOut,orderOut⟩ :=
    protectedFolded_chronological M v γ
      (fun i j h => (keepOld i j).trans (oldLower h))
      oldZero (fun i j h => (freshF i j).trans (freshLower h)) noPivot reverse diagM
  let e₀ := Equiv.sumAssoc (Fin old) (Fin fresh) (Fin a)
  let e₁ := e₀.trans e
  have same (i j : Fin old ⊕ Fin fresh) :
      shifted e M (e₁ (Sum.inl i)) (e₁ (Sum.inl j)) = P i j := by
    change M (e.symm (e (e₀ (Sum.inl i)))) (e.symm (e (e₀ (Sum.inl j)))) = P i j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with (i | i) <;> rcases j with (j | j)
    · exact keepOld i j
    · exact oldZero i (Sum.inl j)
    · exact keepFeed i (fun _ => rfl) j
    · exact freshF i j
  have no (i : Fin old ⊕ Fin fresh) (j : Fin a) :
      shifted e M (e₁ (Sum.inl i)) (e₁ (Sum.inr j)) = 0 := by
    change M (e.symm (e (e₀ (Sum.inl i)))) (e.symm (e (e₀ (Sum.inr j)))) = 0
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with (i | i)
    · exact oldZero i (Sum.inr j)
    · exact noPivot i j
  let C' := born.on_closedPrefix e₁ same no
  have location (i : τ) : C'.stage i = e₁ (Sum.inl (born.stage i)) := rfl
  let eTail : Fin fresh ⊕ Fin a ≃ Fin (fresh+a) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have eOld (i : Fin old) : e (Sum.inl i) = i.castAdd (fresh+a) := rfl
  have eNew (i : Fin fresh ⊕ Fin a) : e (Sum.inr i) = (eTail i).natAdd old := rfl
  refine ⟨shifted e M,v ∘ e.symm,C',lowerOut,diagOut,(orderOut _).2 hM,?_,?_,location⟩
  · intro i j
    rw [← eOld,← eOld]
    simpa only [shifted,Equiv.symm_apply_apply] using keepOld i j
  · intro i j
    obtain ⟨j,rfl⟩ := eTail.surjective j
    rw [← eOld,← eNew]
    simpa only [shifted,Equiv.symm_apply_apply] using oldZero i j

end RKResearch.Certified.SDIRKReusableCohorts
