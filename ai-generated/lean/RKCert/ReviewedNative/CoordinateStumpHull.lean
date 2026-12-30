module
public import RKCert.ReviewedNative.FilteredStumpRank
public import RKCert.ReviewedNative.SplitCoordinateAlgebra

@[expose] public section
namespace RKResearch.Certified.FilteredStump

open RKResearch FiniteRootedTree FilteredShift TreeStumpMinimal PrescribedTreeStump
open RKCert.LinearFiltration
open scoped FiniteRootedTree Classical Matrix BigOperators
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- The coordinate multipliers preserving a dual subspace form a unital
algebra. This lets us apply the existing split-coordinate separation result. -/
def multiplierStabilizer (H : Submodule K (B→ₗ[K] K)) : Subalgebra K B where
  carrier := {z | ∀ f∈H,(LinearMap.mulLeft K z).dualMap f∈H}
  zero_mem' := by
    intro f hf
    have he : (LinearMap.mulLeft K (0:B)).dualMap f=0 := by
      ext v
      simp [LinearMap.dualMap_apply,LinearMap.mulLeft_apply]
    rw [he]
    exact H.zero_mem
  one_mem' := by
    intro f hf
    have he : (LinearMap.mulLeft K (1:B)).dualMap f=f := by
      ext v
      simp [LinearMap.dualMap_apply,LinearMap.mulLeft_apply]
    rwa [he]
  add_mem' := by
    intro x y hx hy f hf
    have he : (LinearMap.mulLeft K (x+y)).dualMap f=
        (LinearMap.mulLeft K x).dualMap f+(LinearMap.mulLeft K y).dualMap f := by
      ext v
      simp [LinearMap.dualMap_apply,LinearMap.mulLeft_apply,add_mul]
    rw [he]
    exact H.add_mem (hx f hf) (hy f hf)
  mul_mem' := by
    intro x y hx hy f hf
    have he : (LinearMap.mulLeft K (x*y)).dualMap f=
        (LinearMap.mulLeft K y).dualMap ((LinearMap.mulLeft K x).dualMap f) := by
      ext v
      simp [LinearMap.dualMap_apply,LinearMap.mulLeft_apply,mul_assoc]
    rw [he]
    exact hy _ (hx f hf)
  algebraMap_mem' := by
    intro r f hf
    have he : (LinearMap.mulLeft K (algebraMap K B r)).dualMap f=r • f := by
      ext v
      simp only [LinearMap.dualMap_apply,LinearMap.mulLeft_apply]
      rw [←Algebra.smul_def,map_smul]
      rfl
    rw [he]
    exact H.smul_mem r hf

variable {ι : Type*} [Fintype ι]

/-- A separating weight family supplies every coordinate multiplier on
any bounded dual hull, independently of the support of the seed. -/
theorem boundedStumpHull_mul_mem (A : Matrix ι ι K) (d : ℕ)
    (W : Submodule K ((ι→K)→ₗ[K] K))
    (hsep : ∀ i j : ι, i≠j → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A j)
    (z : ι→K) {f : (ι→K)→ₗ[K] K}
    (hf : f∈operatorHull (boundedStumpOperators (Graded.mat A) d) W) :
    (LinearMap.mulLeft K z).dualMap f∈operatorHull (boundedStumpOperators (Graded.mat A) d) W := by
  let G := boundedStumpOperators (Graded.mat A) d
  let H := operatorHull G W
  let S := multiplierStabilizer H
  have hS : S=⊤ := by
    apply SplitCoordinateAlgebra.eq_top_of_separates
    intro i j hij
    obtain ⟨t,ht,hne⟩ := hsep i j hij
    refine ⟨⟨Φ t A,?_⟩,hne⟩
    intro f hf
    have hE : (LinearMap.mulLeft K (Φ t A)).dualMap∈G := by
      right
      exact ⟨t,ht,by rw [algebraWeight_matrix]⟩
    exact operatorHull_invariant G W hE hf
  have hz : z∈S := by rw [hS]; trivial
  exact hz f hf

/-- A dual invariant hull containing a jointly full-support row family and all
multiplication operators of a separating family is the entire dual.
No distinct-abscissa or cyclicity assumption is necessary. -/
theorem stumpHull_top_of_separating_weights_and_support
    (A : Matrix ι ι K) (b : ι→K) (d k : ℕ)
    (hb : ∀ i : ι, ∃ f ∈ stumpSpace (Graded.mat A) (Graded.row b) k, f (Pi.single i 1)≠0)
    (hsep : ∀ i j : ι, i≠j → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A j) :
    operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)=⊤ := by
  let D := Graded.mat A
  let G := boundedStumpOperators D d
  let W := stumpSpace D (Graded.row b) k
  let H := operatorHull G W
  have hbot : H.dualCoannihilator=⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    change v=0
    funext i
    obtain ⟨g,hg,hne⟩ := hb i
    have hproj := boundedStumpHull_mul_mem A d W hsep (Pi.single i 1)
      (le_operatorHull G W hg)
    have h := (Submodule.mem_dualCoannihilator v).mp hv _ hproj
    have he : (Pi.single i 1 : ι→K)*v=v i • (Pi.single i 1 : ι→K) := by
      funext j
      by_cases hj : j=i <;> simp [hj]
    change g ((Pi.single i 1 : ι→K)*v)=0 at h
    rw [he,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hne
  change H=⊤
  rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=H),hbot,Submodule.dualAnnihilator_bot]

/-- With no zero output weights the support hypothesis is automatic. -/
theorem stumpHull_top_of_separating_weights
    (A : Matrix ι ι K) (b : ι→K) (d k : ℕ)
    (hb : ∀ i,b i≠0)
    (hsep : ∀ i j : ι, i≠j → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A j) :
    operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)=⊤ := by
  apply stumpHull_top_of_separating_weights_and_support A b d k _ hsep
  intro i
  refine ⟨Graded.row b,read_mem_stumpSpace (Graded.mat A) (Graded.row b) .hole (Nat.zero_le k),?_⟩
  rw [Graded.row_apply,dotProduct,Finset.sum_eq_single i]
  · simpa using hb i
  · intro j _ hj; simp [hj]
  · simp

/-- Separating stage signatures and a jointly full-support row family
turn the stride rank budget into a criterion forcing all same-order
stage relations. The statement permits repeated abscissae and zero
individual output weights. -/
theorem tableau_defects_zero_of_separating_weights_and_support
    {A : Matrix ι ι K} {b : ι→K} {p j k d n : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hpay : j+k+n*d+1≤p)
    (hb : ∀ i : ι, ∃ f ∈ stumpSpace (Graded.mat A) (Graded.row b) k, f (Pi.single i 1)≠0)
    (hsep : ∀ i j : ι, i≠j → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A j)
    (hr : Fintype.card ι≤Module.finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+n) :
    Graded.zeroSpace A j=⊥ := by
  have h := homogeneousDefects_stride_rank_budget (Graded.mat A) (Graded.row b)
    (p:=p) (j:=j) (k:=k) (d:=d) (n:=n)
    (by intro t ht; rw [algebraWeight_matrix,Graded.row_apply]; exact ho t ht) hd hpay
  rw [stumpHull_top_of_separating_weights_and_support A b d k hb hsep,
    finrank_top,Subspace.dual_finrank_eq,Module.finrank_fintype_fun_eq_card,min_eq_left hr,
    homogeneousDefects_matrix_eq] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- The C(2) residual is nonzero for every explicit tableau of order at
least two, including those with dormant initial stages or zero tall-chain
weight. If C(2) held, chronological induction would give c=0. -/
theorem c2_nonzero_of_explicit_order_two {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) (hp : 2≤p)
    (ha : ∀ i j, i≤j → A i j=0) :
    (2:K) • Graded.mat A (Graded.nodes A) ≠ (Graded.nodes A)^2 := by
  intro he
  have hz (n : ℕ) : ∀ i : Fin s,i.val=n → Graded.nodes A i=0 := by
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro i hi
    have hac : Graded.mat A (Graded.nodes A) i=0 := by
      simp only [Graded.mat_apply,Matrix.mulVec,dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : i≤j
      · rw [ha i j hj,zero_mul]
      · have hlt : j.val<n := by
          have hji : j.val < i.val := lt_of_not_ge hj
          omega
        change A i j * Graded.nodes A j = 0
        rw [ih j.val hlt j rfl,mul_zero]
    have hh := congrFun he i
    simp only [Pi.smul_apply,smul_eq_mul,hac,mul_zero,Pi.pow_apply] at hh
    exact eq_zero_of_pow_eq_zero hh.symm
  have hc : Graded.nodes A=0 := by funext i; exact hz i.val i rfl
  have h := ho.hasQuadratureOrder 1 (by omega)
  change (2:K)* (b ⬝ᵥ (Graded.nodes A)^1)=1 at h
  simp [hc] at h

/-- Explicit-stage rank obstruction with no nonzero chain assumption: only
separation by low-order weights and coordinate coverage of the seed
functionals are required. -/
theorem explicit_stride_rank_obstruction {s p k d n : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) (hd : 0<d) (hpay : k+n*d+3≤p)
    (ha : ∀ i j, i≤j → A i j=0)
    (hb : ∀ i : Fin s, ∃ f ∈ stumpSpace (Graded.mat A) (Graded.row b) k, f (Pi.single i 1)≠0)
    (hsep : ∀ i j : Fin s, i≠j → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A j) :
    Module.finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+n<s := by
  by_contra! hr
  have h := tableau_defects_zero_of_separating_weights_and_support
    (j:=2) (k:=k) (d:=d) (n:=n) ho hd (by omega)
    (by intro i; obtain ⟨f,hf,hne⟩ := hb i; refine ⟨f,hf,?_⟩; convert hne using 2; funext j; by_cases ej : j=i <;> simp [ej])
    hsep (by simpa only [Fintype.card_fin] using hr)
  have hc := c2_mem_homogeneousDefects A
  rw [homogeneousDefects_matrix_eq,h,Submodule.mem_bot] at hc
  exact c2_nonzero_of_explicit_order_two ho (by omega) ha (sub_eq_zero.mp hc)

/-- Distinct clocks are the one-vertex separating case. The same bound
as the full-chain theorem holds without cyclicity or a full chain, as
long as the seed stump rows cover every coordinate. -/
theorem explicit_stump_rank_obstruction_distinct_clocks {s p k : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) (hpay : k+3≤p)
    (ha : ∀ i j, i≤j → A i j=0)
    (hb : ∀ i : Fin s, ∃ f ∈ stumpSpace (Graded.mat A) (Graded.row b) k, f (Pi.single i 1)≠0)
    (hsep : Function.Injective (Graded.nodes A)) :
    Module.finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+(p-3-k)<s := by
  apply explicit_stride_rank_obstruction (d:=1) (n:=p-3-k) ho (by omega) (by omega) ha hb
  intro i j hij
  refine ⟨.leaf ◂ .leaf,by decide,?_⟩
  simpa [Φ,Graded.nodes] using (fun h=>hij (hsep h) : Graded.nodes A i≠Graded.nodes A j)

end
end RKResearch.Certified.FilteredStump
