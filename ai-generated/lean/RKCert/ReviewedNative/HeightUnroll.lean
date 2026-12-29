module
public import RKCert.ReviewedNative.ProductCoverAssembly
public import RKCert.ReviewedNative.PrefixLayers
public import RKCert.ReviewedNative.CommonDiagonalHeight

@[expose] public section
namespace RKResearch.Certified.HeightUnroll
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling PrefixLayers RKResearch.FiniteSeries RKResearch.Certified.Graded
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K : Type*} [CommSemiring K] {H s : ℕ}

/-- Repeat the unrestricted tableau in successive layers, reading
only from the immediately preceding layer. -/
def unroll (A : Matrix (Fin s) (Fin s) K) (H : ℕ) :
    Matrix (Σ _ : Fin (H+1),Fin s) (Σ _ : Fin (H+1),Fin s) K :=
  sampledLayers (fun _ : Fin (H+1)=>mat A) (fun _=>LinearMap.id)

theorem unroll_action (A : Matrix (Fin s) (Fin s) K) (v : (Σ _ : Fin (H+1),Fin s)→K)
    (i j : Fin (H+1)) (h : i.val=j.val+1) (k : Fin s) :
    (unroll A H*ᵥv) ⟨i,k⟩=(A*ᵥ(fun l=>v ⟨j,l⟩)) k := by
  simpa [unroll,mat_apply] using
    sampledLayers_action (J:=fun _ : Fin (H+1)=>Fin s)
      (fun _=>mat A) (fun _=>LinearMap.id) v i j h k

theorem unroll_action_zero (A : Matrix (Fin s) (Fin s) K) (v : (Σ _ : Fin (H+1),Fin s)→K)
    (i : Fin (H+1)) (hi : i.val=0) (k : Fin s) :
    (unroll A H*ᵥv) ⟨i,k⟩=0 := by
  simp [Matrix.mulVec,dotProduct,unroll,sampledLayers,hi]

/-- At a layer of depth i, every tree of height at most i has the
original weight, and every tree of greater height has zero weight. -/
theorem unroll_Φ (A : Matrix (Fin s) (Fin s) K) (t : FiniteRootedTree)
    (i : Fin (H+1)) (k : Fin s) :
    Φ t (unroll A H) ⟨i,k⟩ = if treeHeight t≤ i.val then Φ t A k else 0 := by
  induction t generalizing i k with
  | leaf => simp [Φ]
  | butcherProduct t u ht hu =>
    change Φ t (unroll A H) ⟨i,k⟩*(unroll A H*ᵥΦ u (unroll A H)) ⟨i,k⟩=
      if max (treeHeight t) (treeHeight u+1)≤ i.val then Φ t A k*(A*ᵥΦ u A) k else 0
    by_cases hi : i.val=0
    · rw [unroll_action_zero A _ i hi]
      simp [hi]
    · let j : Fin (H+1) := ⟨i.val-1,by have := i.isLt; omega⟩
      have hij : i.val=j.val+1 := by change i.val=i.val-1+1; omega
      have hv : (fun l=>Φ u (unroll A H) ⟨j,l⟩) =
          if treeHeight u≤ j.val then Φ u A else 0 := by
        funext l
        rw [hu j l]
        split <;> rfl
      rw [ht i k,unroll_action A _ i j hij,hv]
      by_cases h1 : treeHeight t≤ i.val <;> by_cases h2 : treeHeight u≤ j.val
      · have hh : max (treeHeight t) (treeHeight u+1)≤ i.val := max_le h1 (by omega)
        simp [h1,h2,hh]
      · have hh : ¬ max (treeHeight t) (treeHeight u+1)≤ i.val := by
          rw [max_le_iff]; omega
        simp [h1,h2,hh]
      · have hh : ¬ max (treeHeight t) (treeHeight u+1)≤ i.val := by
          rw [max_le_iff]; omega
        simp [h1,h2,hh]
      · have hh : ¬ max (treeHeight t) (treeHeight u+1)≤ i.val := by
          rw [max_le_iff]; omega
        simp [h1,h2,hh]

def unrollOutput (b : Fin s→K) (H : ℕ) : (Σ _ : Fin (H+1),Fin s)→K :=
  fun i=>if i.1.val=H then b i.2 else 0

theorem unroll_elementary (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (H : ℕ)
    (t : FiniteRootedTree) :
    unrollOutput b H ⬝ᵥΦ t (unroll A H)=if treeHeight t≤H then b ⬝ᵥΦ t A else 0 := by
  let i : Fin (H+1) := ⟨H,by omega⟩
  rw [dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
  · by_cases h : treeHeight t≤H <;> simp [unrollOutput,i,unroll_Φ,h,dotProduct]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have hn : j.val≠H := fun h=>hj (Fin.ext h)
    simp [unrollOutput,hn]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem exists_erk_height_truncate (A : Matrix (Fin s) (Fin s) K) (H : ℕ) :
    ∃ A' : Matrix (Fin ((H+1)*s)) (Fin ((H+1)*s)) K,
      (∀ i j,i≤ j→A' i j=0) ∧ ∀ b : Fin s→K,∃ b',
        ∀ t : FiniteRootedTree,b' ⬝ᵥΦ t A'=
          if treeHeight t≤H then b ⬝ᵥΦ t A else 0 := by
  have hcard : Fintype.card (Σ _ : Fin (H+1),Fin s)=(H+1)*s := by simp
  rw [←hcard]
  obtain ⟨e,he⟩:=exists_orderedLayerEquiv (J:=fun _ : Fin (H+1)=>Fin s)
  refine ⟨(unroll A H).submatrix e e,?_ ,fun b=>?_⟩
  · intro i j hij
    exact sampledLayers_block_strict (fun _=>mat A) (fun _=>LinearMap.id) _ _ (he i j hij)
  · refine ⟨unrollOutput b H ∘ e,fun t=>?_⟩
    rw [←TreeOrderEquiv.stage e (unroll A H) t]
    exact (Equiv.sum_comp e (fun j=>unrollOutput b H j*Φ t (unroll A H) j)).trans
      (unroll_elementary A b H t)


section Perfect
variable {F B : Type*} [Field F] [Infinite F] [PerfectField F]
  [CommRing B] [Algebra F B] [FiniteDimensional F B] [Nontrivial B]

/-- A bounded-height scalar output needs only linearly many explicit
stages, uniformly in the extension operator and the output satisfying
the height restriction. A single matrix works for all such outputs. -/
theorem exists_erk_height_linear (H : ℕ) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[F] B) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) F,
        (∀ i j,i≤ j→A i j=0) ∧
        ∀ out : B→ₗ[F] F,
          (∀ t : FiniteRootedTree,t.order.val≤p→ H<treeHeight t→ out (algebraWeight D t)=0) →
          ∃ b,∀ t : FiniteRootedTree,t.order.val≤p→ b ⬝ᵥΦ t A=out (algebraWeight D t) := by
  obtain ⟨⟨c,hc,h⟩,_⟩:=ProductCoverAssembly.exists_bounds_over_perfect (K:=F) (B:=B)
  refine ⟨(H+1)*c,Nat.mul_pos (Nat.succ_pos _) hc,fun D p hp=>?_⟩
  obtain ⟨A,hA⟩:=h D p hp
  rw [Nat.mul_assoc]
  obtain ⟨A',hLow,hout⟩:=exists_erk_height_truncate A H
  refine ⟨A',hLow,fun out hv=>?_⟩
  obtain ⟨b,hb⟩:=hA out
  obtain ⟨b',hb'⟩:=hout b
  refine ⟨b',fun t ht=>?_⟩
  rw [hb' t]
  by_cases hh : treeHeight t≤H
  · rw [if_pos hh,hb t ht]
  · rw [if_neg hh,hv t ht (Nat.lt_of_not_ge hh)]

/-- For a prescribed common diagonal, apply height truncation to
the simultaneously shifted reference algebra and tableau. -/
theorem exists_sdirk_height_linear (H : ℕ) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[F] B) (a : F) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) F,
        (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
        ∀ out : B→ₗ[F] F,
          (∀ t : FiniteRootedTree,t.order.val≤p→ H<treeHeight t→
            out (algebraWeight (D-a • LinearMap.id) t)=0) →
          ∃ b,∀ t : FiniteRootedTree,t.order.val≤p→ b ⬝ᵥΦ t A=out (algebraWeight D t) := by
  obtain ⟨c,hc,h⟩:=exists_erk_height_linear (F:=F) (B:=B) H
  refine ⟨c,hc,fun D a p hp=>?_⟩
  obtain ⟨A,hA,hout⟩:=h (D-a • LinearMap.id) p hp
  refine ⟨A+a • 1,?_,?_,fun out hv=>?_⟩
  · intro i j hij
    simp [hA i j hij.le,Matrix.one_apply_ne hij.ne]
  · intro i
    simp [hA i i le_rfl]
  · obtain ⟨b,hb⟩:=hout out hv
    exact ⟨b,fun t ht=>by
      simpa [sub_add_cancel] using algebra_tableau_prefix_shift (D-a • LinearMap.id) out A b p a hb t ht⟩

end Perfect

end
end RKResearch.Certified.HeightUnroll
