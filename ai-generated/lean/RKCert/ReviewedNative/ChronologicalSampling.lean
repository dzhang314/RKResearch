module
public import RKCert.ReviewedNative.RootDegreeSampling
public import RKCert.ReviewedNative.AlgebraSampling

@[expose] public section
namespace RKResearch.Certified.ChronologicalSampling
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling RootDegreeSampling
open scoped FiniteRootedTree Matrix BigOperators Classical
noncomputable section

variable {K B P : Type*} [CommSemiring K] [CommSemiring B] [Algebra K B]
    [CommSemiring P] [Algebra K P]
variable {N : ℕ} {J : Fin N→Type*} [∀ i,Fintype (J i)]

/-- Reconstruction at a prefix can read any earlier batch. -/
def reconstruct (E : ℕ→∀ i,(J i→K)→ₗ[K] B) (p : ℕ) :
    ((Σ i,J i)→K)→ₗ[K] B where
  toFun v := ∑ i,E p i (fun k=>v ⟨i,k⟩)
  map_add' v w := by
    change (∑ i,E p i ((fun k=>v ⟨i,k⟩)+(fun k=>w ⟨i,k⟩)))=_
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ i,E p i (a • (fun k=>v ⟨i,k⟩)))=_
    simp only [map_smul,Finset.smul_sum,RingHom.id_apply]

/-- Block row i uses the reconstruction through order i, not through
order i+1. This is the chronological condition. -/
def stageMatrix (L : B→ₗ[K] P) (S : ∀ i,P→ₐ[K] (J i→K))
    (E : ℕ→∀ i,(J i→K)→ₗ[K] B) :
    Matrix (Σ i,J i) (Σ i,J i) K :=
  fun i j=>sampleMatrix ((S i.1).toLinearMap.comp L) (E i.1.val j.1) i.2 j.2

theorem stageMatrix_action (L : B→ₗ[K] P) (S : ∀ i,P→ₐ[K] (J i→K))
    (E : ℕ→∀ i,(J i→K)→ₗ[K] B) (v : (Σ i,J i)→K)
    (i : Fin N) (k : J i) :
    (stageMatrix L S E *ᵥ v) ⟨i,k⟩ =
    S i (L (reconstruct E i.val v)) k := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sigma]
  change (∑ j, ∑ l, sampleMatrix ((S i).toLinearMap.comp L) (E i.val j) k l*v ⟨j,l⟩)=_
  change _ = (S i).toLinearMap (L (∑ j,E i.val j (fun l=>v ⟨j,l⟩))) k
  rw [map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (sampleMatrix_action ((S i).toLinearMap.comp L) (E i.val j)
    (fun l=>v ⟨j,l⟩)) k

theorem stageMatrix_strict (L : B→ₗ[K] P) (S : ∀ i,P→ₐ[K] (J i→K))
    (E : ℕ→∀ i,(J i→K)→ₗ[K] B)
    (hz : ∀ (p : ℕ) (i : Fin N),p ≤ i.val→E p i=0) (i j : Σ i,J i) (h : i.1≤j.1) :
    stageMatrix L S E i j=0 := by
  simp [stageMatrix,hz _ _ h,sampleMatrix]

/-- Every batch produces the root polynomial in its own sampling
coordinates, with the earlier algebra reconstruction as branch values. -/
theorem batch_stageWeight (L : B→ₗ[K] P) (S : ∀ i,P→ₐ[K] (J i→K))
    (E : ℕ→∀ i,(J i→K)→ₗ[K] B) (i : Fin N) (t : FiniteRootedTree) :
    (fun k=>Φ t (stageMatrix L S E) ⟨i,k⟩)=
      S i (rootPolynomial L (fun u=>reconstruct E i.val (Φ u (stageMatrix L S E))) t) :=
  batch_weight (stageMatrix L S E) (fun k=>⟨i,k⟩) L (S i) _
    (fun u k=>stageMatrix_action L S E _ i k) t

/-- General schedule theorem for chronological sampling. Any earlier
batch in a reconstruction must annihilate the low degrees that could
depend on inaccurate branch values at its chronological position.
The sum must reconstruct the filtered polynomial at the target order. -/
theorem reconstruct_stageWeight (e : P→ₐ[K] B) (L : B→ₗ[K] P)
    (D : B→ₗ[K] B) (S : ∀ i,P→ₐ[K] (J i→K))
    (E : ℕ→∀ i,(J i→K)→ₗ[K] B)
    (hD : ∀ v,e (L v)=D v)
    (V : ℕ→Submodule K P) (mono : Monotone V) (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1)
    (hz : ∀ (p : ℕ) (i : Fin N),p ≤ i.val→E p i=0)
    (hband : ∀ p≤N, ∀ i : Fin N,i.val+1 < p→
      ∀ v∈V (p-i.val-1),E p i (S i v)=0)
    (hsum : ∀ p,0<p → p≤N → ∀ v∈V (p-1), (∑ i,E p i (S i v))=e v)
    (p : ℕ) (hp : p≤N) (t : FiniteRootedTree) (ht : t.order.val≤p) :
    reconstruct E p (Φ t (stageMatrix L S E))=algebraWeight D t := by
  induction p using Nat.strong_induction_on generalizing t with
  | _ p ih =>
    change (∑ i,E p i (fun k=>Φ t (stageMatrix L S E) ⟨i,k⟩))=_
    calc
      _ = ∑ i,E p i (S i (rootPolynomial L (algebraWeight D) t)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p ≤ i.val
        · simp [hz p i hi]
        rw [batch_stageWeight]
        have hfg : ∀ u,u.order.val ≤ i.val→
            reconstruct E i.val (Φ u (stageMatrix L S E))=algebraWeight D u :=
          fun u hu=>ih i.val (by omega) (by omega) u hu
        by_cases hb : i.val+1 < p
        · exact band_reconstruction L _ (algebraWeight D)
            ((E p i).comp (S i).toLinearMap) V mono hone hmul hL i.val (p-i.val-1)
            hfg (hband p hp i hb) t (by omega)
        · rw [base_reconstruction L _ (algebraWeight D) i.val hfg t (by omega)]
      _ = e (rootPolynomial L (algebraWeight D) t) :=
        hsum p (by have h:=t.order.pos; omega) hp _ (mono (by have h:=rootDegree_lt_order t; omega)
          (rootPolynomial_filtered L _ V hone hmul hL t))
      _ = algebraWeight D t := by
        rw [rootPolynomial_algebraWeight e L D hD t,eval_sampledAlgebraWeight e L D hD t]

/-- Convert the chronological batches to an ordinary explicit tableau
with the sum of the batch widths. All prefix outputs use the same A. -/
theorem exists_erk_from_schedule (e : P→ₐ[K] B) (L : B→ₗ[K] P)
    (D : B→ₗ[K] B) (S : ∀ i,P→ₐ[K] (J i→K))
    (E : ℕ→∀ i,(J i→K)→ₗ[K] B)
    (hD : ∀ v,e (L v)=D v)
    (V : ℕ→Submodule K P) (mono : Monotone V) (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1)
    (hz : ∀ (p : ℕ) (i : Fin N),p ≤ i.val→E p i=0)
    (hband : ∀ p≤N, ∀ i : Fin N,i.val+1 < p→
      ∀ v∈V (p-i.val-1),E p i (S i v)=0)
    (hsum : ∀ p,0<p → p≤N → ∀ v∈V (p-1), (∑ i,E p i (S i v))=e v) :
    ∃ A : Matrix (Fin (∑ i,Fintype.card (J i))) (Fin (∑ i,Fintype.card (J i))) K,
      (∀ i j,i≤j→A i j=0) ∧
      (∀ p≤N,∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  rw [←Fintype.card_sigma]
  obtain ⟨q,hq⟩ := exists_orderedLayerEquiv (J:=J)
  refine ⟨(stageMatrix L S E).submatrix q q, ?_,?_⟩
  · intro i j h
    exact stageMatrix_strict L S E hz _ _ (hq i j h)
  · intro p hp out
    refine ⟨sampleOutput out (reconstruct E p) ∘ q,?_⟩
    intro t ht
    rw [←TreeOrderEquiv.stage q (stageMatrix L S E) t]
    change ∑ i, sampleOutput out (reconstruct E p) (q i) *
      Φ t (stageMatrix L S E) (q i) = _
    rw [Equiv.sum_comp q (fun j=>sampleOutput out (reconstruct E p) j *
      Φ t (stageMatrix L S E) j)]
    change sampleOutput out (reconstruct E p) ⬝ᵥΦ t (stageMatrix L S E)=_
    rw [sampleOutput_action,reconstruct_stageWeight e L D S E hD V mono hone hmul hL hz hband hsum p hp t ht]

section Periodic
variable {I : Type*} [Fintype I]

/-- A band vanishing through degree d can be reused for d+1 consecutive
target orders. Its current batch index is the last multiple of d+1. -/
def bandBatch (p d : ℕ) : ℕ := (d+1)*((p-1)/(d+1))

theorem bandBatch_spec {p d : ℕ} (h : d<p-1) :
    d+1≤bandBatch p d ∧ bandBatch p d<p ∧
      p≤bandBatch p d+(d+1) ∧ (d+1)∣bandBatch p d := by
  exact batch_period p (d+1) (by omega) (by omega)

/-- Coefficients for the scheduled base sampler and all active periodic
bands at a given prefix. These are zero on every future batch. -/
def scheduled (d : I→ℕ)
    (F : ∀ i,(J i→K)→ₗ[K] B)
    (G : ∀ i,I→(J i→K)→ₗ[K] B) (p : ℕ) (i : Fin N) :
    (J i→K)→ₗ[K] B :=
  (if i.val+1=p then F i else 0)+
    ∑ a,if d a<p-1 ∧ i.val=bandBatch p (d a) then G i a else 0

theorem scheduled_zero (d : I→ℕ)
    (F : ∀ i,(J i→K)→ₗ[K] B) (G : ∀ i,I→(J i→K)→ₗ[K] B)
    (p : ℕ) (i : Fin N) (hi : p ≤ i.val) :
    scheduled d F G p i=0 := by
  have hbase : i.val+1≠p := by omega
  rw [scheduled,if_neg hbase,zero_add]
  apply Finset.sum_eq_zero
  intro a _
  apply if_neg
  rintro ⟨h,he⟩
  have hs := (bandBatch_spec h).2.1
  omega

theorem scheduled_band (d : I→ℕ)
    (F : ∀ i,(J i→K)→ₗ[K] B) (G : ∀ i,I→(J i→K)→ₗ[K] B)
    (S : ∀ i,P→ₐ[K] (J i→K)) (T : I→(P→ₗ[K] B))
    (V : ℕ→Submodule K P) (mono : Monotone V)
    (hT : ∀ a v,v∈V (d a)→T a v=0)
    (hG : ∀ i a,d a+1 ≤ i.val → (d a+1)∣i.val →
      ∀ v,G i a (S i v)=T a v)
    (p : ℕ) (i : Fin N) (hi : i.val+1 < p)
    (v : P) (hv : v∈V (p-i.val-1)) :
    scheduled d F G p i (S i v)=0 := by
  have hbase : i.val+1≠p := by omega
  simp only [scheduled,if_neg hbase,zero_add,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  split_ifs with h
  · obtain ⟨ha,he⟩:=h
    have hs := bandBatch_spec ha
    have h₁ : d a+1 ≤ i.val := by rw [he]; exact hs.1
    have h₂ : (d a+1)∣i.val := by rw [he]; exact hs.2.2.2
    have h₃ : p-i.val-1≤d a := by have hh:=hs.2.2.1; omega
    rw [hG i a h₁ h₂]
    exact hT a v (mono h₃ hv)
  · rfl

/-- Periodic band coefficients telescope to the target map on the
filtered polynomial space. The bands need not be dyadic or nested. -/
theorem scheduled_sum (d : I→ℕ)
    (F : ∀ i,(J i→K)→ₗ[K] B) (G : ∀ i,I→(J i→K)→ₗ[K] B)
    (S : ∀ i,P→ₐ[K] (J i→K)) (T₀ : P→ₗ[K] B)
    (T : I→(P→ₗ[K] B)) (e : P→ₐ[K] B) (V : ℕ→Submodule K P)
    (mono : Monotone V)
    (hT : ∀ a v,v∈V (d a)→T a v=0)
    (hF : ∀ i v,F i (S i v)=T₀ v)
    (hG : ∀ i a,d a+1 ≤ i.val → (d a+1)∣i.val →
      ∀ v,G i a (S i v)=T a v)
    (hfull : ∀ v∈V (N-1),T₀ v+∑ a,T a v=e v)
    (p : ℕ) (hp : 0<p) (hpN : p≤N) (v : P) (hv : v∈V (p-1)) :
    (∑ i,scheduled d F G p i (S i v))=e v := by
  simp only [scheduled,LinearMap.add_apply,LinearMap.sum_apply,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  -- Put the base sum and the double sum in separately usable forms.
  have hbase : (∑ i : Fin N,(if i.val+1=p then F i else 0) (S i v))=T₀ v := by
    let j : Fin N := ⟨p-1,by omega⟩
    rw [Finset.sum_eq_single j]
    · have hj : j.val+1=p := by change p-1+1=p; omega
      rw [if_pos hj,hF]
    · intro i _ hi
      have hn : i.val+1≠p := by
        intro he
        apply hi
        apply Fin.ext
        change i.val=p-1
        omega
      rw [if_neg hn]
      rfl
    · intro hn
      exact (hn (Finset.mem_univ j)).elim
  have hbands (a : I) :
      (∑ i : Fin N,(if d a<p-1 ∧ i.val=bandBatch p (d a) then G i a else 0) (S i v))=T a v := by
    by_cases ha : d a<p-1
    · have hs := bandBatch_spec ha
      let j : Fin N := ⟨bandBatch p (d a),by have := hs.2.1; omega⟩
      rw [Finset.sum_eq_single j]
      · rw [if_pos ⟨ha,rfl⟩]
        exact hG j a hs.1 hs.2.2.2 v
      · intro i _ hi
        rw [if_neg]
        · rfl
        · rintro ⟨_,he⟩
          exact hi (Fin.ext he)
      · intro hn
        exact (hn (Finset.mem_univ j)).elim
    · have hz : T a v=0 := hT a v (mono (by omega) hv)
      rw [hz]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h=>ha h.1)]
      rfl
  rw [hbase]
  simp only [hbands]
  exact hfull v (mono (Nat.sub_le_sub_right hpN 1) hv)

/-- Periodic degree-band sampling yields one explicit matrix with
exactly the sum of the batch sizes and all prefix output maps. -/
theorem exists_erk_from_periodic_bands
    (e : P→ₐ[K] B) (L : B→ₗ[K] P) (D : B→ₗ[K] B)
    (d : I→ℕ) (S : ∀ i,P→ₐ[K] (J i→K))
    (F : ∀ i,(J i→K)→ₗ[K] B) (G : ∀ i,I→(J i→K)→ₗ[K] B)
    (T₀ : P→ₗ[K] B) (T : I→(P→ₗ[K] B))
    (hD : ∀ v,e (L v)=D v)
    (V : ℕ→Submodule K P) (mono : Monotone V) (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1)
    (hT : ∀ a v,v∈V (d a)→T a v=0)
    (hF : ∀ i v,F i (S i v)=T₀ v)
    (hG : ∀ i a,d a+1 ≤ i.val → (d a+1)∣i.val →
      ∀ v,G i a (S i v)=T a v)
    (hfull : ∀ v∈V (N-1),T₀ v+∑ a,T a v=e v) :
    ∃ A : Matrix (Fin (∑ i,Fintype.card (J i))) (Fin (∑ i,Fintype.card (J i))) K,
      (∀ i j,i≤j→A i j=0) ∧
      (∀ p≤N,∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  refine exists_erk_from_schedule e L D S (scheduled d F G) hD V mono hone hmul hL
    (scheduled_zero d F G) (fun p _ => scheduled_band d F G S T V mono hT hG p) ?_
  exact scheduled_sum d F G S T₀ T e V mono hT hF hG hfull
end Periodic

end
end RKResearch.Certified.ChronologicalSampling
