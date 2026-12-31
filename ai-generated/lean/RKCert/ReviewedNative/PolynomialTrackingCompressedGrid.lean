module
public import RKCert.ReviewedNative.PolynomialTrackingVectorStep
public import RKCert.ReviewedNative.PolynomialTrackingTerminalGrid
public import RKCert.ReviewedNative.PolynomialTrackingSeries
@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open RKResearch FiniteRootedTree Polynomial RKResearch.FiniteSeries
open RKResearch.Certified.HeightUnroll RKResearch.Certified.CausalStageMerge
open RKResearch.Certified.AlgebraSampling
open scoped Matrix BigOperators FiniteRootedTree
noncomputable section
variable {K : Type*} [Field K]

/-- A full interpolation grid followed by a smaller final layer. -/
abbrev CompressedIndex (L m n : ℕ) :=
  Σ l : Fin (L+1), Fin (if l.val=0 then 1 else if l.val=L then n else m)

theorem compressedIndex_card (L m n : ℕ) (hL : 1≤L) :
    Fintype.card (CompressedIndex L m n)=1+(L-1)*m+n := by
  cases L with
  | zero => omega
  | succ L =>
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ite_true,
      Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.succ.injEq, Nat.add_sub_cancel]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ite_true]
    have hsum : (∑ i : Fin L, if i.val=L then n else m)=L*m := by
      simp [show ∀ i : Fin L, i.val≠L from fun i=>i.isLt.ne]
    rw [hsum]
    omega

def compressedKeep (L m n : ℕ) (hn : n≤m) :
    CompressedIndex L m n ↪ TrackingStage L m where
  toFun i := ⟨i.1,⟨i.2.val,by
    have h := i.2.isLt
    by_cases h0 : i.1.val=0
    · simpa [h0] using h
    · by_cases hL : i.1.val=L
      · have hL0 : L≠0 := by omega
        simp [hL,hL0] at h ⊢
        omega
      · simpa [h0,hL] using h⟩⟩
  inj' := by
    intro i j h
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    have he : i=j := congrArg Sigma.fst h
    subst j
    have hh := congrArg (fun x : TrackingStage L m=>x.2.val) h
    have hk : k=l := Fin.ext hh
    subst l
    rfl

theorem compressedKeep_range (L m n : ℕ) (hn : n≤m) (i : TrackingStage L m)
    (hi : i.1.val < L ∨ i.2.val < n) : i∈Set.range (compressedKeep L m n hn) := by
  rcases i with ⟨l,k⟩
  change l.val < L ∨ k.val < n at hi
  have hk : k.val < (if l.val=0 then 1 else if l.val=L then n else m) := by
    have h := k.isLt
    by_cases h0 : l.val=0
    · simpa [h0] using h
    · by_cases hL : l.val=L
      · have hL0 : L≠0 := by omega
        simp [hL,hL0] at h ⊢
        omega
      · simpa [h0,hL] using h
  exact ⟨⟨l,⟨k.val,hk⟩⟩,rfl⟩

theorem compressedWeight_support (L m n : ℕ) (hL : 1≤L) (hn : n≤m)
    (b : Fin (m+1)→K) (hb : ∀ i : Fin (m+1), n < i.val → b i=0)
    (i : TrackingStage L m) (hi : i∉Set.range (compressedKeep L m n hn)) :
    foldedWeights (@redirect L m) (unrollOutput b L) i=0 := by
  have h1 : ¬ i.1.val < L := fun h=>hi (compressedKeep_range L m n hn i (Or.inl h))
  have h2 : ¬ i.2.val < n := fun h=>hi (compressedKeep_range L m n hn i (Or.inr h))
  unfold foldedWeights
  apply Finset.sum_eq_zero
  intro j hj
  have he := (Finset.mem_filter.mp hj).2
  by_cases hjL : j.1.val=L
  · have hj2 : j.2.val≠0 := by
      intro hz
      have h := congrArg (fun k : TrackingStage L m=>k.1.val) he
      simp [redirect,hz,origin] at h
      omega
    have hj0 : j.1.val≠0 := by omega
    have h : j.2.val-1=i.2.val := by
      rw [redirect,dite_eq_right (show ¬ (j.1.val=0 ∨ j.2.val=0) from fun h=>h.elim hj0 hj2)] at he
      exact congrArg (fun k : TrackingStage L m=>k.2.val) he
    simp [unrollOutput,hjL,hb j.2 (by omega)]
  · simp [unrollOutput,hjL]

theorem exists_compressedEmbedding (L m n : ℕ) (hL : 1≤L) (hn : n≤m)
    (b : Fin (m+1)→K) (hb : ∀ i : Fin (m+1), n < i.val → b i=0) :
    ∃ g : Fin (1+(L-1)*m+n) ↪ TrackingStage L m,
      (∀ i j : Fin (1+(L-1)*m+n),i≤j→(g i).1≤(g j).1) ∧
      (∀ j : TrackingStage L m,j.1.val < L→j∈Set.range g) ∧
      (∀ j∉Set.range g,foldedWeights (@redirect L m) (unrollOutput b L) j=0) := by
  have hcard := compressedIndex_card L m n hL
  obtain ⟨e,he⟩ := exists_orderedLayerEquiv (J:=fun l : Fin (L+1)=>Fin (if l.val=0 then 1 else if l.val=L then n else m))
  let f : Fin (1+(L-1)*m+n) ≃ CompressedIndex L m n := (finCongr hcard.symm).trans e
  let g : Fin (1+(L-1)*m+n) ↪ TrackingStage L m := f.toEmbedding.trans (compressedKeep L m n hn)
  have hm : ∀ i j : Fin (1+(L-1)*m+n),i≤j→(g i).1≤(g j).1 := by
    intro i j hij
    change (e ((finCongr hcard.symm) i)).1≤(e ((finCongr hcard.symm) j)).1
    exact he _ _ hij
  have hr : Set.range g=Set.range (compressedKeep L m n hn) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨f j,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨f.symm j,by simp [g]⟩
  exact ⟨g,hm,fun j hj=>by rw [hr]; exact compressedKeep_range L m n hn j (Or.inl hj),
    fun j hj=>compressedWeight_support L m n hL hn b hb j (by rwa [hr] at hj)⟩
theorem primitiveOutput_moment_general (p d m : ℕ) (c : Fin m→ℝ)
    (hc : Function.Injective c) (hd : d<m) :
    ∑ j, primitiveOutput p c j*c j^d = if d<p then (1:ℝ)/(d+1) else 0 := by
  by_cases hdp : d<p
  · rw [ite_eq_left hdp]
    have h := primitiveRow_monomial p c hc d hdp hd 1
    simp only [one_pow] at h
    change ((d+1:ℕ):ℝ)*(∑ j, primitiveOutput p c j*c j^d)=1 at h
    push_cast at h
    have hne : (d:ℝ)+1≠0 := by positivity
    apply (eq_div_iff hne).mpr
    linarith
  · rw [ite_eq_right hdp]
    exact primitiveRow_monomial_zero p d c hc (by omega) hd 1

/-- Uniform compressed real tracking tableau, with ordinary order exactly
p. The same tableau tracks scalar polynomial damping and every vector
residual satisfying the vanishing filtration, independently of the state space. -/
theorem exists_compressed_real_tracking_full_series (p M : ℕ)
    (hp : 3≤p) (hM : p≤M) :
    ∃ (A : Matrix (Fin (1+(p-2)*M+(M-p/2))) (Fin (1+(p-2)*M+(M-p/2))) ℝ)
      (b : Fin (1+(p-2)*M+(M-p/2))→ℝ),
      (∀ i j,i≤j→A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b ∧
      TracksPolynomials p (M-p) A b ∧
      (∀ ν : Type u, Vector.TracksVector (ν:=ν) p M A b) ∧
      (∀ t : FiniteRootedTree, p < (t.order:ℕ) → (t.order:ℕ)≤M+1 → b ⬝ᵥ Φ t A=0) := by
  obtain ⟨c,b,hc,h0,hz,hmom⟩ := exists_terminal_grid p M hp hM
  have hb : SameMoments c b (primitiveOutput p c) M := by
    intro d hd
    rw [hmom d hd,primitiveOutput_moment_general p d (M+1) c hc (by omega)]
    simp [truncMoment,div_eq_mul_inv]
  obtain ⟨e,he,hr,hzero⟩ := exists_compressedEmbedding (p-1) M (M-p/2) (by omega) (by omega) b hz
  have hbudget : p+(M-p)=M := by omega
  have hb' : SameMoments c b (primitiveOutput p c) (p+(M-p)) := by rwa [hbudget]
  have H := compressed_tracking_tableau p (M-p) (by omega) c hc h0 (by omega) b hb' e he hr hzero
  have hh : p-1-1=p-2 := by omega
  rw [←hh]
  refine ⟨_,_,H.1,H.2.1,H.2.2.1,H.2.2.2,?_,?_⟩
  · intro ν
    exact (Vector.compressed_vector_tracking (ν:=ν) p M (by omega) hM c hc h0 le_rfl b hb e he hr hzero).2.2.2
  · intro t ht ht'
    exact compressed_tracking_zero_grades p M c hc h0 le_rfl b hb e hr hzero t ht ht'

/-- Uniform compressed real tracking tableau, with ordinary order exactly
p. The same tableau tracks scalar polynomial damping and every vector
residual satisfying the vanishing filtration, independently of the state space. -/
theorem exists_compressed_real_tracking_all (p M : ℕ)
    (hp : 3≤p) (hM : p≤M) :
    ∃ (A : Matrix (Fin (1+(p-2)*M+(M-p/2))) (Fin (1+(p-2)*M+(M-p/2))) ℝ)
      (b : Fin (1+(p-2)*M+(M-p/2))→ℝ),
      (∀ i j,i≤j→A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b ∧
      TracksPolynomials p (M-p) A b ∧
      ∀ ν : Type u, Vector.TracksVector (ν:=ν) p M A b := by
  obtain ⟨A,b,hA,ho,hn,hs,hv,_⟩ := exists_compressed_real_tracking_full_series p M hp hM
  exact ⟨A,b,hA,ho,hn,hs,hv⟩

/-- Specialization to an arbitrary coordinate type. -/
theorem exists_compressed_real_tracking (ν : Type*) (p M : ℕ)
    (hp : 3≤p) (hM : p≤M) :
    ∃ (A : Matrix (Fin (1+(p-2)*M+(M-p/2))) (Fin (1+(p-2)*M+(M-p/2))) ℝ)
      (b : Fin (1+(p-2)*M+(M-p/2))→ℝ),
      (∀ i j,i≤j→A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b ∧
      Vector.TracksVector (ν:=ν) p M A b := by
  obtain ⟨A,b,hA,ho,hn,_,hv⟩ := exists_compressed_real_tracking_all p M hp hM
  exact ⟨A,b,hA,ho,hn,hv ν⟩
end
end RKResearch.Certified.PolynomialTracking
