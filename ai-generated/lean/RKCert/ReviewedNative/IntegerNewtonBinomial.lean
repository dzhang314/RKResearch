module
public import RKCert.ReviewedNative.IntegerNewtonUniversal
public import RKCert.ReviewedNative.IntegerNewtonResidue

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonBinomial
open RKResearch FiniteRootedTree PrefixRowModule FiniteFieldPrefixCodes SignatureHeightModel
open IntegerNewtonTree IntegerNewtonUniversal IntegerNewtonGeneration IntegerNewtonDifference IntegerNewtonMatrix
open scoped Matrix Classical BigOperators FiniteRootedTree
noncomputable section

theorem differenceMatrix_map {ι R : Type*} [Fintype ι] [CommRing R] (m : ι→ι→ℕ)
    (f : ℤ→+*R) :
    (differenceMatrix (R:=ℤ) m).map f = differenceMatrix m := by
  ext i j
  simp [differenceMatrix,map_prod,map_mul,map_pow,map_neg,map_one,map_natCast]

theorem stageMatrix_map {ι R : Type*} [Fintype ι] [CommRing R] (m : ι→ι→ℕ)
    (f : ℤ→+*R) :
    (stageMatrix (R:=ℤ) m).map f = stageMatrix m := by
  ext i j
  have he := congrArg (fun D : Matrix ι ι R=>D i j) (differenceMatrix_map m f)
  simp [stageMatrix,map_sum,map_mul,map_natCast,←differenceMatrix_map m f]

variable (p : ℕ) {R : Type*} [CommRing R]
local notation "q" => Ordinary.gridSize (p+1)
local notation "hq" => Ordinary.gridSize_large (p+1)
local notation "T" => T' p
local instance : Fintype T := Fintype.ofFinite _

theorem mapped_root_polynomial [BinomialRing R] (x : T→R) (w : T) :
    (∏ i,(∑ j,x j*(B p j i:R))^m p w i) =
      ∑ t,binomialCoefficientRing x (m p t)*(B p t w:R) := by
  let f := Int.castRingHom R
  have hB : (B p).map f = differenceMatrix (m p) * (W p).map f := by
    unfold B
    rw [Matrix.map_mul,differenceMatrix_map]
  have hW (t w : T) : (W p).map f t w =
      ∏ v,(∑ u,stageMatrix (m p) t u * (W p).map f u v)^m p w v := by
    have he := congrArg f (weight_eq p t w)
    change ((W p).map f) t w = f (∏ v,(∑ u,A p t u * W p u v)^m p w v) at he
    rw [he]
    simp only [map_prod,map_pow,map_sum,map_mul]
    have ha : (A p).map f = stageMatrix (m p) := stageMatrix_map _ f
    simp_rw [←ha]
    rfl
  have hz (i j : T) (hne : i≠j) (hle : grade p j≤grade p i) :
      (B p).map f i j=0 := by
    change f (B p i j)=0
    rw [(transformed_tree_symmetry p j).1 i hne hle,map_zero]
  exact root_newton_ring (m p) (grade p) p (m_injective p) (m_closed p)
    (m_weighted_complete p) (m_paid p) ((W p).map f) ((B p).map f) hB hW hz x w

theorem rootMonomial_classes_ring (z : T→R) (t : FiniteRootedTree) (ht : t.order.val≤p+1) :
    rootMonomial R (fun u=>z (c p u)) t = ∏ i,z i ^ m p (c p t) i := by
  classical
  induction t with
  | leaf => simp [rootMonomial,m_class_leaf]
  | butcherProduct t u iht ihu =>
    have ht' : t.order.val≤p+1 := by simp only [order,PNat.add_coe] at ht; omega
    rw [rootMonomial,iht ht']
    simp_rw [m_class_product p t u ht,pow_add,Finset.prod_mul_distrib]
    congr 1
    simp [pow_ite]

def mappedOutput (k : ℕ) : (T→R) →ₗ[R] Prefix R k where
  toFun x := fun t=>∑ j,x j * (B p j (c p t.val):R)
  map_add' x y := by funext t; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by funext t; simp [mul_assoc,Finset.mul_sum]

theorem feasible_le_mapped [BinomialRing R] (k : ℕ) (hk : k≤p+1) :
    feasible R k ≤ (mappedOutput (R:=R) p k).range := by
  classical
  induction k with
  | zero =>
    intro f _
    refine ⟨0,funext fun t=>?_⟩
    have ht := t.property
    have hp := t.val.order.pos
    omega
  | succ k ih =>
    change Submodule.span R _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hx⟩ := ih (by omega) z.property
    refine ⟨fun j=>binomialCoefficientRing x (m p j),funext fun t=>?_⟩
    change (∑ j,binomialCoefficientRing x (m p j)*(B p j (c p t.val):R)) =
      rootMonomial R (extend R z.val) t.val
    rw [←mapped_root_polynomial p x]
    have ht : t.val.order.val≤p+1 := t.property.trans hk
    rw [←rootMonomial_classes_ring p (fun i=>∑ j,x j*(B p j i:R)) t.val ht]
    apply rootMonomial_congr (p:=k) R _ _ _ t.val t.property
    intro u hu
    rw [extend, dif_pos hu]
    exact congrFun hx ⟨u,hu⟩

theorem mappedOutput_eq_outputPrefix (k : ℕ) (hk : k≤p+1) (x : T→R) :
    mappedOutput p k x =
      outputPrefix ((A p).map (Int.castRingHom R))
        (fun u=>∑ j,x j * ((differenceMatrix (R:=ℤ) (m p) j u):R)) k := by
  classical
  funext t
  change (∑ j,x j * (B p j (c p t.val):R)) =
    ∑ u,(∑ j,x j * ((differenceMatrix (R:=ℤ) (m p) j u):R))*Φ t.val ((A p).map (Int.castRingHom R)) u
  have hphi (u : T) : Φ t.val ((A p).map (Int.castRingHom R)) u = (W p u (c p t.val):R) := by
    have he := congrFun (RKResearch.map_Φ (Int.castRingHom R) t.val (A p)) u
    change ((Φ (R:=ℤ) t.val (A p) u):R) = Φ t.val ((A p).map (Int.castRingHom R)) u at he
    rw [phi_weight p t.val (t.property.trans hk)] at he
    exact he.symm
  simp_rw [hphi]
  simp only [B,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The same literal integer tableau generates every feasible prefix
over a binomial ring, including signed abscissae. -/
theorem feasible_eq_binomial_canonical [BinomialRing R] (k : ℕ) (hk : k≤p+1) :
    feasible R k=(outputMap ((A p).map (Int.castRingHom R)) k).range := by
  apply le_antisymm
  · intro f hf
    obtain ⟨x,rfl⟩ := feasible_le_mapped p k hk hf
    exact ⟨fun u=>∑ j,x j * ((differenceMatrix (R:=ℤ) (m p) j u):R),
      (mappedOutput_eq_outputPrefix p k hk x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact outputPrefix_mem _ _ _

theorem mappedOutput_mem (x : T→R) : mappedOutput p (p+1) x∈feasible R (p+1) := by
  rw [mappedOutput_eq_outputPrefix p (p+1) le_rfl x]
  exact outputPrefix_mem _ _ _

/-- The canonical output module over a binomial ring is free, even
if the ring is not a field and the tree symmetry factors are nonunits. -/
def binomialEquiv [BinomialRing R] :
    (T→R) ≃ₗ[R] feasible R (p+1) := by
  classical
  letI := BinomialRing.toIsAddTorsionFree (R:=R)
  let F := (mappedOutput (R:=R) p (p+1)).codRestrict _ (mappedOutput_mem p)
  apply LinearEquiv.ofBijective F
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨G,hG,hdet⟩ := tree_symmetry_factorization p
    have hz (j : T) : ∑ i,x i * (B p i j:R)=0 := by
      have he := congrArg (fun z : feasible R (p+1)=>z.val (rep q hq p j)) hx
      change (∑ i,x i*(B p i (c p (rep q hq p j).val):R))=0 at he
      have hc : c p (rep q hq p j).val=j := classOf_rep q hq p j
      exact (congrArg (fun k : T=>∑ i,x i*(B p i k:R)) hc).symm.trans he
    have hh := (IntegerNewtonResidue.mapped_matrix_kernel (B p) (symmetry p) G hG hdet
      (Int.castRingHom R) x).mp hz
    funext i
    have he : symmetry p i • x i=0 := by
      rw [zsmul_eq_mul,mul_comm]
      exact hh i
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (symmetry_ne_zero p i)).mp he
  · intro y
    obtain ⟨x,hx⟩ := feasible_le_mapped p (p+1) le_rfl y.property
    exact ⟨x,Subtype.ext hx⟩

theorem binomial_lower [BinomialRing R] [Nontrivial R] {s : ℕ}
    (A' : Matrix (Fin s) (Fin s) R)
    (hU : (outputMap A' (p+1)).range=feasible R (p+1)) :
    Fintype.card T ≤ s := by
  let F := (outputMap A' (p+1)).codRestrict _ (fun x=>outputPrefix_mem A' x (p+1))
  have hf : Function.Surjective F := by
    intro y
    have hy : y.val ∈ (outputMap A' (p+1)).range := hU.symm ▸ y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  let L := (binomialEquiv (R:=R) p).symm.toLinearMap.comp F
  have hl : Function.Surjective L := (binomialEquiv (R:=R) p).symm.surjective.comp hf
  have h := LinearMap.finrank_le_finrank_of_surjective hl
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h

theorem binomial_exact_erk [BinomialRing R] :
    ∃ A' : Matrix (Fin (Fintype.card T)) (Fin (Fintype.card T)) R,
      (∀ i j,i≤j→A' i j=0) ∧ (outputMap A' (p+1)).range=feasible R (p+1) := by
  obtain ⟨e,he⟩ := HeightGridAssembly.exists_height_orderedEquiv (grade p)
  let C := (A p).map (Int.castRingHom R)
  refine ⟨C.submatrix e e,?_,?_⟩
  · intro i j hij
    change (A p (e i) (e j):R)=0
    rw [stage_grade_zero p _ _ (he i j hij),Int.cast_zero]
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact outputPrefix_mem (C.submatrix e e) x (p+1)
    · intro f hf
      obtain ⟨x,hx⟩ := (feasible_eq_binomial_canonical (R:=R) p (p+1) le_rfl) ▸ hf
      exact ⟨x ∘ e,(outputPrefix_reindex e C x (p+1)).trans hx⟩


end
end RKResearch.Certified.IntegerNewtonBinomial
