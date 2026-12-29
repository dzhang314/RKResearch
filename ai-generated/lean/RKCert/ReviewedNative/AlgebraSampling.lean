module
public import RKCert.ReviewedNative.FilteredShift
public import RKCert.ReviewedNative.TreeStumpMinimal
public import RKCert.ReviewedNative.TreeOrderEquiv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
namespace RKResearch.Certified.AlgebraSampling
open RKResearch FiniteRootedTree FilteredShift
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A scalar sample for the tree polynomial. X samples the affine
coordinates of extension applied to an algebra element. -/
def sampleWeight (D : B→ₗ[R] B) (X : B→ₗ[R] (ι→R)) : FiniteRootedTree→(ι→R)
  | .leaf => 1
  | .butcherProduct t u => sampleWeight D X t * X (algebraWeight D u)

def sampleMatrix (X : B→ₗ[R] (ι→R)) (E : (κ→R)→ₗ[R] B) :
    Matrix ι κ R := fun i j=>X (E (Pi.single j 1)) i

def sampleOutput (out : B→ₗ[R] R) (E : (κ→R)→ₗ[R] B) :
    κ→R := fun j=>out (E (Pi.single j 1))

theorem coordinateBasisSum (v : κ→R) :
    (∑ j,v j • (Pi.single j 1 : κ→R))=v := by
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · simp
  · intro j _ h
    simp [h.symm]
  · intro h
    exact (h (Finset.mem_univ k)).elim

omit [Fintype ι] in
theorem sampleMatrix_action (X : B→ₗ[R] (ι→R)) (E : (κ→R)→ₗ[R] B) (v : κ→R) :
    sampleMatrix X E *ᵥv=X (E v) := by
  have hv := coordinateBasisSum v
  funext i
  conv_rhs=>rw [←hv,map_sum,map_sum]
  simp only [Matrix.mulVec,dotProduct,sampleMatrix,Finset.sum_apply,map_smul,Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem sampleOutput_action (out : B→ₗ[R] R) (E : (κ→R)→ₗ[R] B) (v : κ→R) :
    sampleOutput out E ⬝ᵥv=out (E v) := by
  have hv := coordinateBasisSum v
  conv_rhs=>rw [←hv,map_sum,map_sum]
  simp only [dotProduct,sampleOutput,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- Reconstruction on the tree samples through a finite order suffices
for a finite unrestricted tableau, independent of the dimension of B. -/
theorem sample_tableau_Φ (D : B→ₗ[R] B) (X : B→ₗ[R] (ι→R)) (E : (ι→R)→ₗ[R] B)
    (p : ℕ) (h : ∀ t,t.order.val≤p → E (sampleWeight D X t)=algebraWeight D t)
    (t : FiniteRootedTree) (ht : t.order.val≤p) :
    Φ t (sampleMatrix X E)=sampleWeight D X t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht' hu' =>
    have ht0:=t.order.pos
    have hu0:=u.order.pos
    simp only [order,PNat.add_coe] at ht
    simp only [Φ,sampleWeight,ht' (by omega),hu' (by omega),sampleMatrix_action,h u (by omega)]

theorem sample_tableau_elementary (D : B→ₗ[R] B) (out : B→ₗ[R] R)
    (X : B→ₗ[R] (ι→R)) (E : (ι→R)→ₗ[R] B) (p : ℕ)
    (h : ∀ t,t.order.val≤p → E (sampleWeight D X t)=algebraWeight D t)
    (t : FiniteRootedTree) (ht : t.order.val≤p) :
    sampleOutput out E ⬝ᵥΦ t (sampleMatrix X E)=out (algebraWeight D t) := by
  rw [sample_tableau_Φ D X E p h t ht,sampleOutput_action,h t ht]

/- Bridge from polynomial (or any filtered algebra) sampling to the
abstract reconstruction hypothesis. -/
section FilteredAlgebra
variable {P : Type*} [CommSemiring P] [Algebra R P]

def sampledAlgebraWeight (e : P→ₐ[R] B) (L : B→ₗ[R] P) :=
  algebraWeight (L.comp e.toLinearMap)

theorem eval_sampledAlgebraWeight (e : P→ₐ[R] B) (L : B→ₗ[R] P)
    (D : B→ₗ[R] B) (h : ∀ v,e (L v)=D v) (t : FiniteRootedTree) :
    e (sampledAlgebraWeight e L t)=algebraWeight D t := by
  induction t with
  | leaf => exact map_one e
  | butcherProduct t u ht hu =>
    change e (sampledAlgebraWeight e L t * L (e (sampledAlgebraWeight e L u)))=_
    rw [map_mul,h,ht,hu]
    rfl

omit [Fintype ι] in
theorem sample_eq_algebraSample (e : P→ₐ[R] B) (L : B→ₗ[R] P) (D : B→ₗ[R] B)
    (S : P→ₐ[R] (ι→R)) (h : ∀ v,e (L v)=D v) (t : FiniteRootedTree) :
    S (sampledAlgebraWeight e L t)=sampleWeight D (S.toLinearMap.comp L) t := by
  induction t with
  | leaf => exact map_one S
  | butcherProduct t u ht hu =>
    change S (sampledAlgebraWeight e L t*L (e (sampledAlgebraWeight e L u)))=_
    rw [map_mul,ht,eval_sampledAlgebraWeight e L D h u]
    rfl

theorem sampledAlgebraWeight_filtered (e : P→ₐ[R] B) (L : B→ₗ[R] P)
    (V : ℕ→Submodule R P) (mono : Monotone V) (one_mem : (1:P)∈V 0)
    (mul_mem : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (linear_mem : ∀ v,L v∈V 1) (t : FiniteRootedTree) :
    sampledAlgebraWeight e L t∈V (t.order.val-1) := by
  induction t with
  | leaf => exact one_mem
  | butcherProduct t u ht hu =>
    have h := mul_mem (t.order.val-1) 1 (sampledAlgebraWeight e L t)
      (L (e (sampledAlgebraWeight e L u))) ht (linear_mem _)
    have hpos:=t.order.pos
    have hu0:=u.order.pos
    have hh : t.order.val-1+1≤ (t ◂ u).order.val-1 := by
      simp only [order,PNat.add_coe]; omega
    exact mono hh h

omit [Fintype ι] in
theorem filtered_reconstruction (e : P→ₐ[R] B) (L : B→ₗ[R] P)
    (D : B→ₗ[R] B) (S : P→ₐ[R] (ι→R)) (E : (ι→R)→ₗ[R] B)
    (h : ∀ v,e (L v)=D v)
    (V : ℕ→Submodule R P) (mono : Monotone V) (one_mem : (1:P)∈V 0)
    (mul_mem : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (linear_mem : ∀ v,L v∈V 1) (p : ℕ)
    (hE : ∀ v∈V (p-1),E (S v)=e v) :
    ∀ t,t.order.val≤p→E (sampleWeight D (S.toLinearMap.comp L) t)=algebraWeight D t := by
  intro t ht
  rw [←sample_eq_algebraSample e L D S h t,hE]
  · exact eval_sampledAlgebraWeight e L D h t
  · exact mono (Nat.sub_le_sub_right ht 1)
      (sampledAlgebraWeight_filtered e L V mono one_mem mul_mem linear_mem t)


end FilteredAlgebra

section Layers
variable {p : ℕ} {J : Fin p→Type*} [∀ i,Fintype (J i)]

def sampledLayers (X : ∀ i,B→ₗ[R] (J i→R)) (E : ∀ i,(J i→R)→ₗ[R] B) :
    Matrix (Σ i,J i) (Σ i,J i) R :=
  fun i j=>if i.1.val=j.1.val+1 then sampleMatrix (X i.1) (E j.1) i.2 j.2 else 0

def sampledLayerOutput (out : B→ₗ[R] R) (E : ∀ i,(J i→R)→ₗ[R] B) :
    (Σ i,J i)→R := fun i=>if i.1.val+1=p then sampleOutput out (E i.1) i.2 else 0

theorem sampledLayers_action (X : ∀ i,B→ₗ[R] (J i→R))
    (E : ∀ i,(J i→R)→ₗ[R] B) (v : (Σ i,J i)→R)
    (i j : Fin p) (h : i.val=j.val+1) (k : J i) :
    (sampledLayers X E *ᵥv) ⟨i,k⟩=X i (E j (fun l=>v ⟨j,l⟩)) k := by
  rw [←sampleMatrix_action (X i) (E j)]
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro l _
    simp [sampledLayers,h]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro l _
    have hn : i.val≠a.val+1 := by
      intro he
      exact ha (Fin.ext (by omega))
    simp [sampledLayers,hn]
  · intro hn
    exact (hn (Finset.mem_univ j)).elim

theorem sampledLayers_Φ (D : B→ₗ[R] B)
    (X : ∀ i,B→ₗ[R] (J i→R)) (E : ∀ i,(J i→R)→ₗ[R] B)
    (h : ∀ i t,t.order.val≤ i.val+1 → E i (sampleWeight D (X i) t)=algebraWeight D t)
    (t : FiniteRootedTree) (i : Fin p) (ht : t.order.val≤ i.val+1) (k : J i) :
    Φ t (sampledLayers X E) ⟨i,k⟩=sampleWeight D (X i) t k := by
  induction t generalizing i with
  | leaf => rfl
  | butcherProduct t u ht' hu' =>
    have ht0:=t.order.pos
    have hu0:=u.order.pos
    have hp : i.val>0 := by
      simp only [order,PNat.add_coe] at ht
      omega
    let j : Fin p := ⟨i.val-1,by have := i.isLt; omega⟩
    have hij : i.val=j.val+1 := by
      change i.val=i.val-1+1; omega
    have hu : u.order.val≤ j.val+1 := by
      simp only [order,PNat.add_coe] at ht
      omega
    have hh : t.order.val≤ i.val+1 := by
      simp only [order,PNat.add_coe] at ht
      omega
    change Φ t (sampledLayers X E) ⟨i,k⟩ *
      (sampledLayers X E*ᵥΦ u (sampledLayers X E)) ⟨i,k⟩=
      sampleWeight D (X i) t k * X i (algebraWeight D u) k
    rw [ht' i hh k,sampledLayers_action X E _ i j hij]
    have he : (fun l=>Φ u (sampledLayers X E) ⟨j,l⟩)=sampleWeight D (X j) u := by
      funext l
      exact hu' j hu l
    rw [he,h j u hu]

theorem sampledLayers_elementary (D : B→ₗ[R] B) (out : B→ₗ[R] R)
    (X : ∀ i,B→ₗ[R] (J i→R)) (E : ∀ i,(J i→R)→ₗ[R] B)
    (hp : 0<p)
    (h : ∀ i t,t.order.val≤ i.val+1→E i (sampleWeight D (X i) t)=algebraWeight D t)
    (t : FiniteRootedTree) (ht : t.order.val≤p) :
    sampledLayerOutput out E ⬝ᵥΦ t (sampledLayers X E)=out (algebraWeight D t) := by
  let i : Fin p := ⟨p-1,by omega⟩
  have hi : i.val+1=p := by change p-1+1=p; omega
  rw [dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
  · rw [←h i t (by omega),←sampleOutput_action out (E i)]
    apply Finset.sum_congr rfl
    intro k _
    rw [sampledLayerOutput,if_pos hi,sampledLayers_Φ D X E h t i (by omega) k]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have hn : j.val+1≠p := by
      intro he
      exact hj (Fin.ext (by omega))
    simp [sampledLayerOutput,hn]
  · intro hn
    exact (hn (Finset.mem_univ i)).elim

omit [∀ i,Fintype (J i)] in
theorem sampledLayers_block_strict (X : ∀ i,B→ₗ[R] (J i→R))
    (E : ∀ i,(J i→R)→ₗ[R] B) (i j : Σ i,J i) (h : i.1≤ j.1) :
    sampledLayers X E i j=0 := by
  have hn : i.1.val≠j.1.val+1 := by
    change i.1.val≤ j.1.val at h
    omega
  simp [sampledLayers,hn]

/-- Enumerate all dependent stage blocks in chronological order. -/
theorem exists_orderedLayerEquiv :
    ∃ e : Fin (Fintype.card (Σ i,J i))≃(Σ i,J i),
      ∀ i j,i≤ j → (e i).1≤ (e j).1 := by
  let n := Fintype.card (Σ i,J i)+1
  let key (x : Σ i,J i) : ℕ := n*x.1.val+(Fintype.equivFin (J x.1) x.2).val
  have hcard (i : Fin p) : Fintype.card (J i)≤Fintype.card (Σ i,J i) :=
    Fintype.card_le_of_injective (fun x=>Sigma.mk i x) (by intro x y h; cases h; rfl)
  have hbound (x : Σ i,J i) : (Fintype.equivFin (J x.1) x.2).val<n := by
    have h:=(Fintype.equivFin (J x.1) x.2).isLt
    have hh:=hcard x.1
    omega
  have hmono (x y : Σ i,J i) (h : key x≤key y) : x.1≤y.1 := by
    change x.1.val≤y.1.val
    by_contra! hh
    have hn : n*y.1.val+n≤n*x.1.val := by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hh
    have hb:=hbound y
    change n*x.1.val+(Fintype.equivFin (J x.1) x.2).val≤
      n*y.1.val+(Fintype.equivFin (J y.1) y.2).val at h
    omega
  have hinj : Function.Injective key := by
    intro x y h
    have hxy := le_antisymm (hmono x y h.le) (hmono y x h.ge)
    obtain ⟨i,x⟩:=x
    obtain ⟨j,y⟩:=y
    change i=j at hxy
    subst j
    congr 1
    apply (Fintype.equivFin (J i)).injective
    apply Fin.ext
    change n*i.val+(Fintype.equivFin (J i) x).val=n*i.val+(Fintype.equivFin (J i) y).val at h
    omega
  let _ : LinearOrder (Σ i,J i) := LinearOrder.lift' key hinj
  let f := Fintype.orderIsoFinOfCardEq (Σ i,J i) rfl
  refine ⟨f.toEquiv,fun i j h=>?_⟩
  apply hmono
  exact f.monotone h


end Layers
section Ordered
variable {K C : Type*} [CommSemiring K] [CommSemiring C] [Algebra K C]
variable {p : ℕ} {J : Fin p→Type*} [∀ i,Fintype (J i)]

/-- Finite-order sampled reconstruction gives a chronological ERK
matrix with exactly the sum of the layer cardinalities, simultaneously
for every linear output functional. -/
theorem exists_erk_from_samples_uniform (D : C→ₗ[K] C)
    (X : ∀ i,C→ₗ[K] (J i→K)) (E : ∀ i,(J i→K)→ₗ[K] C) (hp : 0<p)
    (h : ∀ i t,t.order.val≤ i.val+1→E i (sampleWeight D (X i) t)=algebraWeight D t) :
    ∃ A : Matrix (Fin (∑ i,Fintype.card (J i))) (Fin (∑ i,Fintype.card (J i))) K,
      (∀ i j,i≤ j→A i j=0) ∧
      (∀ out : C→ₗ[K] K, ∃ b,∀ t : FiniteRootedTree,t.order.val≤p→b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  rw [←Fintype.card_sigma]
  obtain ⟨e,he⟩:=exists_orderedLayerEquiv (J:=J)
  refine ⟨(sampledLayers X E).submatrix e e,?_,?_⟩
  · intro i j hij
    exact sampledLayers_block_strict X E _ _ (he i j hij)
  · intro out
    refine ⟨sampledLayerOutput out E ∘ e,?_⟩
    intro t ht
    rw [←TreeOrderEquiv.stage e (sampledLayers X E) t]
    exact (Equiv.sum_comp e (fun j=>sampledLayerOutput out E j * Φ t (sampledLayers X E) j)).trans
      (sampledLayers_elementary D out X E hp h t ht)

/-- Finite-order sampled reconstruction gives a chronological ERK
matrix with exactly the sum of the layer cardinalities. -/
theorem exists_erk_from_samples (D : C→ₗ[K] C) (out : C→ₗ[K] K)
    (X : ∀ i,C→ₗ[K] (J i→K)) (E : ∀ i,(J i→K)→ₗ[K] C) (hp : 0<p)
    (h : ∀ i t,t.order.val≤ i.val+1→E i (sampleWeight D (X i) t)=algebraWeight D t) :
    ∃ A : Matrix (Fin (∑ i,Fintype.card (J i))) (Fin (∑ i,Fintype.card (J i))) K,
      ∃ b,
      (∀ i j,i≤ j→A i j=0) ∧
      (∀ t : FiniteRootedTree,t.order.val≤p→b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨A,hA,hout⟩:=exists_erk_from_samples_uniform D X E hp h
  obtain ⟨b,hb⟩:=hout out
  exact ⟨A,b,hA,hb⟩

end Ordered
section Shifted
variable {K C : Type*} [CommRing K] [CommRing C] [Algebra K C]
variable {p : ℕ} {J : Fin p→Type*} [∀ i,Fintype (J i)]

theorem exists_sdirk_from_samples_uniform (D : C→ₗ[K] C) (a : K)
    (X : ∀ i,C→ₗ[K] (J i→K)) (E : ∀ i,(J i→K)→ₗ[K] C) (hp : 0<p)
    (h : ∀ i t,t.order.val≤ i.val+1→
      E i (sampleWeight (D-a • LinearMap.id) (X i) t)=algebraWeight (D-a • LinearMap.id) t) :
    ∃ A : Matrix (Fin (∑ i,Fintype.card (J i))) (Fin (∑ i,Fintype.card (J i))) K,
      (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
      (∀ out : C→ₗ[K] K, ∃ b,∀ t : FiniteRootedTree,t.order.val≤p→b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨A,hA,hout⟩:=exists_erk_from_samples_uniform (D-a • LinearMap.id) X E hp h
  refine ⟨A+a • 1,?_,?_,?_⟩
  · intro i j hij
    simp [hA i j hij.le,Matrix.one_apply_ne hij.ne]
  · intro i
    simp [hA i i le_rfl]
  · intro out
    obtain ⟨b,hb⟩:=hout out
    refine ⟨b,fun t ht=>?_⟩
    have hs:=algebra_tableau_prefix_shift (D-a • LinearMap.id) out A b p a hb t ht
    simpa [sub_add_cancel] using hs

theorem exists_sdirk_from_samples (D : C→ₗ[K] C) (out : C→ₗ[K] K) (a : K)
    (X : ∀ i,C→ₗ[K] (J i→K)) (E : ∀ i,(J i→K)→ₗ[K] C) (hp : 0<p)
    (h : ∀ i t,t.order.val≤ i.val+1→
      E i (sampleWeight (D-a • LinearMap.id) (X i) t)=algebraWeight (D-a • LinearMap.id) t) :
    ∃ A : Matrix (Fin (∑ i,Fintype.card (J i))) (Fin (∑ i,Fintype.card (J i))) K,
      ∃ b,
      (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
      (∀ t : FiniteRootedTree,t.order.val≤p→b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨A,hA,hd,hout⟩:=exists_sdirk_from_samples_uniform D a X E hp h
  obtain ⟨b,hb⟩:=hout out
  exact ⟨A,b,hA,hd,hb⟩

end Shifted


end
end RKResearch.Certified.AlgebraSampling
