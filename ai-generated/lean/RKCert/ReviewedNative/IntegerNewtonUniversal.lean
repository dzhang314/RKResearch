module
public import RKCert.ReviewedNative.IntegerNewtonTree
public import RKCert.ReviewedNative.IntegerNewtonGeneration

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonUniversal
open RKResearch FiniteRootedTree PrefixRowModule FiniteFieldPrefixCodes SignatureHeightModel
open IntegerNewtonTree IntegerNewtonGeneration IntegerNewtonDifference IntegerNewtonMatrix
open scoped Classical Matrix FiniteRootedTree BigOperators
noncomputable section

variable (p : ℕ)
local notation "q" => Ordinary.gridSize (p+1)
local notation "hq" => Ordinary.gridSize_large (p+1)
local notation "T" => T' p
local instance : Fintype T := Fintype.ofFinite _

theorem m_paid (t : T) : weightedOrder (grade p) (m p t)≤p := by
  have he := grade_eq p t
  have hc := grade_class p (rep q hq p t).val (rep q hq p t).property
  rw [show c p (rep q hq p t).val=t from classOf_rep q hq p t] at hc
  have hp := (rep q hq p t).property
  omega

theorem root_polynomial (x : T→ℤ) (w : T) :
    (∏ i,(∑ j,x j*B p j i)^m p w i) =
      ∑ t,binomialCoefficient x (m p t)*B p t w := by
  exact root_newton (m p) (grade p) p (m_injective p) (m_closed p) (m_weighted_complete p)
    (m_paid p) (W p) (B p) rfl (weight_eq p)
    (fun i j=>(transformed_tree_symmetry p j).1 i) x w

theorem rootMonomial_classes (z : T→ℤ) (t : FiniteRootedTree) (ht : t.order.val≤p+1) :
    rootMonomial ℤ (fun u=>z (c p u)) t = ∏ i,z i ^ m p (c p t) i := by
  classical
  induction t with
  | leaf => simp [rootMonomial,m_class_leaf]
  | butcherProduct t u iht ihu =>
    have ht' : t.order.val≤p+1 := by simp only [order,PNat.add_coe] at ht; omega
    rw [rootMonomial,iht ht']
    simp_rw [m_class_product p t u ht,pow_add,Finset.prod_mul_distrib]
    congr 1
    simp [pow_ite]

def transformedOutput (k : ℕ) : (T→ℤ) →ₗ[ℤ] Prefix ℤ k where
  toFun x := fun t=>∑ j,x j * B p j (c p t.val)
  map_add' x y := by
    funext t
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp [mul_assoc,Finset.mul_sum]

/-- For each smaller cutoff, the transformed rows of the literal
integer tableau already generate the entire feasible output module. -/
theorem feasible_le_transformed (k : ℕ) (hk : k≤p+1) :
    feasible ℤ k ≤ (transformedOutput p k).range := by
  classical
  induction k with
  | zero =>
    intro f _
    refine ⟨0,funext fun t=>?_⟩
    have ht := t.property
    have hp := t.val.order.pos
    omega
  | succ k ih =>
    change Submodule.span ℤ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hx⟩ := ih (by omega) z.property
    refine ⟨fun j=>binomialCoefficient x (m p j),funext fun t=>?_⟩
    change (∑ j,binomialCoefficient x (m p j)*B p j (c p t.val)) =
      rootMonomial ℤ (extend ℤ z.val) t.val
    rw [←root_polynomial p x]
    have ht : t.val.order.val≤p+1 := t.property.trans hk
    rw [←rootMonomial_classes p (fun i=>∑ j,x j*B p j i) t.val ht]
    apply rootMonomial_congr (p:=k) ℤ _ _ _ t.val t.property
    intro u hu
    rw [extend, dif_pos hu]
    exact congrFun hx ⟨u,hu⟩

theorem transformedOutput_eq_outputPrefix (k : ℕ) (hk : k≤p+1) (x : T→ℤ) :
    transformedOutput p k x =
      outputPrefix (A p) (fun u=>∑ j,x j * differenceMatrix (m p) j u) k := by
  classical
  funext t
  change (∑ j,x j * B p j (c p t.val)) =
    ∑ u,(∑ j,x j * differenceMatrix (m p) j u)*Φ t.val (A p) u
  simp_rw [phi_weight p t.val (t.property.trans hk)]
  change _ = ∑ u,(∑ j,x j * differenceMatrix (m p) j u)*W p u (c p t.val)
  simp only [B,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem transformedOutput_mem (k : ℕ) (hk : k≤p+1) (x : T→ℤ) :
    transformedOutput p k x ∈ feasible ℤ k := by
  rw [transformedOutput_eq_outputPrefix p k hk]
  exact outputPrefix_mem _ _ _

theorem feasible_eq_transformed (k : ℕ) (hk : k≤p+1) :
    feasible ℤ k=(transformedOutput p k).range :=
  le_antisymm (feasible_le_transformed p k hk)
    (by rintro _ ⟨x,rfl⟩; exact transformedOutput_mem p k hk x)

theorem feasible_eq_canonical (k : ℕ) (hk : k≤p+1) :
    feasible ℤ k=(outputMap (A p) k).range := by
  apply le_antisymm
  · intro f hf
    obtain ⟨x,rfl⟩ := feasible_le_transformed p k hk hf
    exact ⟨fun u=>∑ j,x j * differenceMatrix (m p) j u,
      (transformedOutput_eq_outputPrefix p k hk x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact outputPrefix_mem _ _ _

/-- Indexing the same integral tableau by nondecreasing order gives
a genuine explicit method with exactly one stage per tree class. -/
theorem exists_integral_universal_erk :
    ∃ A' : Matrix (Fin (Fintype.card T)) (Fin (Fintype.card T)) ℤ,
      (∀ i j,i≤j→A' i j=0) ∧ (outputMap A' (p+1)).range=feasible ℤ (p+1) := by
  obtain ⟨e,he⟩ := HeightGridAssembly.exists_height_orderedEquiv (grade p)
  refine ⟨(A p).submatrix e e,fun i j hij=>stage_grade_zero p _ _ (he i j hij),?_⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact outputPrefix_mem ((A p).submatrix e e) x (p+1)
  · intro f hf
    obtain ⟨x,hx⟩ := (feasible_eq_canonical p (p+1) le_rfl) ▸ hf
    exact ⟨x ∘ e,(outputPrefix_reindex e (A p) x (p+1)).trans hx⟩

end
end RKResearch.Certified.IntegerNewtonUniversal
