module
public import RKCert.ReviewedNative.FiniteFieldPrefixCodes
public import RKCert.ReviewedNative.LowerSetGrid

@[expose] public section
namespace RKResearch.Certified.HeightGridAssembly
open RKResearch FiniteRootedTree PrefixRowModule
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {R T : Type*} [CommRing R] [Fintype T]

def earlier (h : T → ℕ) (i : T) := {j : T // h j < h i}

noncomputable instance (h : T → ℕ) (i : T) : Fintype (earlier h i) := by
  classical
  unfold earlier
  infer_instance

def earlyW (h : T → ℕ) (W : Matrix T T R) (i : T) :
    Matrix (earlier h i) (earlier h i) R :=
  W.submatrix Subtype.val Subtype.val

def stageRow (h : T → ℕ) (W G : Matrix T T R) (i : T) : earlier h i → R :=
  (fun j : earlier h i => G i j.val) ᵥ* (earlyW h W i)⁻¹

def heightMatrix (h : T → ℕ) (W G : Matrix T T R) : Matrix T T R :=
  fun i j => if hj : h j < h i then stageRow h W G i ⟨j,hj⟩ else 0

theorem heightMatrix_support (h : T → ℕ) (W G : Matrix T T R)
    (i j : T) (hij : h i ≤ h j) : heightMatrix h W G i j = 0 := by
  simp [heightMatrix,not_lt_of_ge hij]

/-- The earlier-height square submatrices supply all the extension
values, while higher-height values are zero on earlier stages. -/
theorem heightMatrix_action (h : T → ℕ) (W G : Matrix T T R)
    (hW : ∀ i j,h i < h j → W i j = 0)
    (hG : ∀ i j,h i ≤ h j → G i j = 0)
    (hdet : ∀ i, IsUnit (earlyW h W i).det) :
    heightMatrix h W G * W = G := by
  classical
  ext i k
  change (∑ j, heightMatrix h W G i j * W j k) = _
  have hsum : (∑ j, heightMatrix h W G i j * W j k) =
      ∑ j : earlier h i,stageRow h W G i j * W j.val k := by
    let L := Finset.univ.filter (fun j : T => h j < h i)
    have hL : L ⊆ Finset.univ := Finset.subset_univ _
    rw [←Finset.sum_subset hL (fun j _ hj => by
      have hh : h i ≤ h j := by simpa [L] using hj
      rw [heightMatrix_support h W G i j hh,zero_mul])]
    rw [Finset.sum_subtype (p := fun j : T => h j < h i) L (fun j => by simp [L])]
    apply Finset.sum_congr rfl
    intro j _
    simp [heightMatrix,j.property]
  rw [hsum]
  by_cases hk : h k < h i
  · have he : stageRow h W G i ᵥ* earlyW h W i = fun j : earlier h i => G i j.val := by
      rw [stageRow,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ (hdet i),Matrix.vecMul_one]
    exact congrFun he ⟨k,hk⟩
  · rw [hG i k (le_of_not_gt hk)]
    apply Finset.sum_eq_zero
    intro j _
    rw [hW j.val k (j.property.trans_le (le_of_not_gt hk)),mul_zero]

/-- A finite family of desired tree columns and extension columns
satisfying the height hypotheses is realized by one actual stage per
index. No scalar division except the stated invertible matrices. -/
theorem heightMatrix_realizes (p : ℕ) (h : T → ℕ) (W G : Matrix T T R)
    (c : FiniteRootedTree → T)
    (hleaf : ∀ i,W i (c .leaf)=1)
    (hprod : ∀ t u : FiniteRootedTree,(t ◂ u).order.val ≤ p →
      ∀ i,W i (c (t ◂ u)) = W i (c t)*G i (c u))
    (hW : ∀ i j,h i < h j → W i j = 0)
    (hG : ∀ i j,h i ≤ h j → G i j = 0)
    (hdet : ∀ i, IsUnit (earlyW h W i).det) :
    ∀ t : FiniteRootedTree,t.order.val ≤ p →
      Φ t (heightMatrix h W G) = fun i => W i (c t) := by
  have hmul := heightMatrix_action h W G hW hG hdet
  intro t ht
  induction t with
  | leaf => funext i; exact (hleaf i).symm
  | butcherProduct t u ih ih' =>
    have ht0 := t.order.pos
    have hu0 := u.order.pos
    simp only [order,PNat.add_coe] at ht
    rw [Φ,ih (by omega),ih' (by omega)]
    funext i
    change W i (c t)*(∑ j,heightMatrix h W G i j*W j (c u)) = W i (c (t ◂ u))
    rw [show (∑ j,heightMatrix h W G i j*W j (c u)) = G i (c u) from
      congrFun (congrFun hmul i) (c u),hprod t u (by simpa only [order,PNat.add_coe] using ht) i]

/-- An enumeration by nondecreasing height follows by ordering finite
indices lexicographically by height and any initial enumeration. -/
theorem exists_height_orderedEquiv (h : T → ℕ) :
    ∃ e : Fin (Fintype.card T) ≃ T, ∀ i j,i ≤ j → h (e i) ≤ h (e j) := by
  let n := Fintype.card T+1
  let key (x : T) : ℕ := n*h x+(Fintype.equivFin T x).val
  have hmono (a b : T) (hab : key a ≤ key b) : h a ≤ h b := by
    by_contra! hn
    have hh : n*h b+n ≤ n*h a := by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hn
    have hbound := (Fintype.equivFin T b).isLt
    change n*h a+(Fintype.equivFin T a).val ≤ n*h b+(Fintype.equivFin T b).val at hab
    omega
  have hinj : Function.Injective key := by
    intro a b he
    have hab := le_antisymm (hmono a b he.le) (hmono b a he.ge)
    apply (Fintype.equivFin T).injective
    apply Fin.ext
    change n*h a+(Fintype.equivFin T a).val = n*h b+(Fintype.equivFin T b).val at he
    rw [hab] at he
    omega
  let _ : LinearOrder T := LinearOrder.lift' key hinj
  let f := Fintype.orderIsoFinOfCardEq T rfl
  exact ⟨f.toEquiv,fun i j hij => hmono _ _ (f.monotone hij)⟩

/-- Uniform actual ERK realization from abstract height-grid data,
with exactly one stage for every member of the finite index type. -/
theorem exists_height_grid_erk (p : ℕ) (h : T → ℕ) (W G : Matrix T T R)
    (c : FiniteRootedTree → T)
    (hleaf : ∀ i,W i (c .leaf)=1)
    (hprod : ∀ t u : FiniteRootedTree,(t ◂ u).order.val ≤ p →
      ∀ i,W i (c (t ◂ u)) = W i (c t)*G i (c u))
    (hW : ∀ i j,h i < h j → W i j = 0)
    (hG : ∀ i j,h i ≤ h j → G i j = 0)
    (hdet : ∀ i, IsUnit (earlyW h W i).det)
    (hfull : IsUnit W.det) :
    ∃ A : Matrix (Fin (Fintype.card T)) (Fin (Fintype.card T)) R,
      (∀ i j,i ≤ j → A i j=0) ∧
      ∀ f : T → R, ∃ b, ∀ t : FiniteRootedTree,t.order.val≤p →
        b ⬝ᵥ Φ t A=f (c t) := by
  obtain ⟨e,he⟩ := exists_height_orderedEquiv h
  let B := heightMatrix h W G
  refine ⟨B.submatrix e e,fun i j hij => heightMatrix_support h W G (e i) (e j) (he i j hij),fun f => ?_⟩
  let b := f ᵥ* W⁻¹
  have hb : b ᵥ* W=f := by
    change (f ᵥ* W⁻¹) ᵥ* W = f
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hfull,Matrix.vecMul_one]
  refine ⟨b ∘ e,fun t ht => ?_⟩
  rw [←TreeOrderEquiv.stage e B t]
  rw [show (b ∘ e) ⬝ᵥ (Φ t B ∘ e)=b ⬝ᵥ Φ t B from
    Equiv.sum_comp e (fun j => b j*Φ t B j)]
  rw [heightMatrix_realizes p h W G c hleaf hprod hW hG hdet t ht]
  exact congrFun hb (c t)

section LowerSet
variable [Nontrivial R] {q : ℕ}

def gridWeights (x : Fin q → R) (m : T → T → Fin q) : Matrix T T R :=
  Matrix.of (fun a b => ∏ j,x (m a j)^(m b j).val)

def gridExtensions (x : Fin q → R) (m : T → T → Fin q) : Matrix T T R :=
  Matrix.of (fun a b => x (m a b))

/-- The full abstract Newton grid theorem: a height-invariant lower
set of actual exponent vectors, together with the root multiplicity
rules, yields exactly one chronological stage per vector. -/
theorem exists_lowerSet_height_grid (p : ℕ) (h : T → ℕ) (m : T → T → Fin q)
    (x : Fin q → R) (xzero : ∀ i : Fin q,i.val = 0 → x i = 0)
    (hx : ∀ i j,i ≠ j → IsUnit (x j-x i)) (hm : Function.Injective m)
    (hL : ∀ b : T, ∀ a : T → Fin q,(∀ i,a i ≤ m b i) →
      ∃ t,m t = a ∧ h t ≤ h b)
    (hchild : ∀ a j,h a ≤ h j → (m a j).val = 0)
    (hheight : ∀ a b,h a < h b → ∃ j,h a ≤ h j ∧ 0 < (m b j).val)
    (c : FiniteRootedTree → T)
    (hleaf : ∀ j,(m (c .leaf) j).val = 0)
    (hprod : ∀ t u : FiniteRootedTree,(t ◂ u).order.val ≤ p →
      ∀ j (v : R), v^(m (c (t ◂ u)) j).val =
        v^(m (c t) j).val * (if j=c u then v else 1)) :
    ∃ A : Matrix (Fin (Fintype.card T)) (Fin (Fintype.card T)) R,
      (∀ i j,i ≤ j → A i j=0) ∧
      ∀ f : T → R, ∃ b, ∀ t : FiniteRootedTree,t.order.val≤p →
        b ⬝ᵥ Φ t A=f (c t) := by
  classical
  let W := gridWeights x m
  let G := gridExtensions x m
  apply exists_height_grid_erk p h W G c
  · intro i
    change (∏ j,x (m i j)^(m (c .leaf) j).val) = 1
    simp [hleaf]
  · intro t u ht i
    change (∏ j,x (m i j)^(m (c (t ◂ u)) j).val) =
      (∏ j,x (m i j)^(m (c t) j).val)*x (m i (c u))
    simp_rw [hprod t u ht,Finset.prod_mul_distrib]
    simp
  · intro a b hab
    obtain ⟨j,hj,hpos⟩ := hheight a b hab
    change (∏ j,x (m a j)^(m b j).val)=0
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [xzero _ (hchild a j hj),zero_pow (ne_of_gt hpos)]
  · intro a j hj
    exact xzero _ (hchild a j hj)
  · intro i
    change IsUnit (Matrix.of (fun a b : earlier h i => ∏ j,x (m a.val j)^(m b.val j).val)).det
    apply LowerSetGrid.indexed_grid_det_unit x (fun a : earlier h i => m a.val)
    · intro a b hab
      exact Subtype.ext (hm hab)
    · exact hx
    · intro b a ha
      obtain ⟨t,ht,hb⟩ := hL b.val a ha
      exact ⟨⟨t,hb.trans_lt b.property⟩,ht⟩
  · change IsUnit (Matrix.of (fun a b : T => ∏ j,x (m a j)^(m b j).val)).det
    exact LowerSetGrid.indexed_grid_det_unit x m hm hx
      (fun b a ha => by obtain ⟨t,ht,_⟩:=hL b a ha;exact ⟨t,ht⟩)

end LowerSet

end
end RKResearch.Certified.HeightGridAssembly
