module
public import RKCert.ReviewedNative.IntegerNewtonRecursion
public import RKCert.ReviewedNative.SignatureHeightModel

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonTree
open RKResearch FiniteRootedTree FiniteSeries FiniteFieldPrefixCodes TreeSignatureStability SignatureHeightModel
open IntegerNewtonDifference IntegerNewtonMatrix IntegerNewtonRecursion
open scoped Classical Matrix FiniteRootedTree BigOperators
noncomputable section

variable (p : ℕ)
abbrev T' := SignatureHeightModel.T (Ordinary.gridSize (p+1)) (Ordinary.gridSize_large (p+1)) p
local notation "q" => Ordinary.gridSize (p+1)
local notation "hq" => Ordinary.gridSize_large (p+1)
local notation "T" => T' p
local instance : Fintype T := Fintype.ofFinite _

def m (t u : T) : ℕ := (mult q hq p t u).val
abbrev h (t : T) := height q hq p t
abbrev c (t : FiniteRootedTree) := classOf q hq p t

theorem m_injective : Function.Injective (m p) := by
  intro t u he
  apply mult_injective q hq p
  funext j
  exact Fin.ext (congrFun he j)

theorem m_closed (t : T) (a : T→ℕ) (ha : ∀ i,a i≤m p t i) : ∃ u,m p u=a := by
  let a' (i : T) : Fin q := ⟨a i, (ha i).trans_lt (mult q hq p t i).isLt⟩
  obtain ⟨u,hu,_⟩ := mult_lower_closed q hq p t a' ha
  exact ⟨u,funext fun i=>congrArg Fin.val (congrFun hu i)⟩

theorem m_child_zero (t u : T) (hu : h p t≤h p u) : m p t u=0 :=
  mult_child_zero q hq p t u hu

def grade (t : T) : ℕ :=
  1 + ∑ i, if _hi : h p i < h p t then grade i * m p t i else 0
termination_by h p t

theorem grade_eq (t : T) : grade p t=1+weightedOrder (grade p) (m p t) := by
  rw [grade]
  congr 1
  unfold weightedOrder
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h p i < h p t
  · simp [hi]
  · simp [hi,m_child_zero p t i (Nat.le_of_not_lt hi)]

theorem grade_pos (t : T) : 0<grade p t := by rw [grade_eq]; omega

def symmetry (t : T) : ℤ :=
  ∏ i, (if _hi : h p i < h p t then symmetry i ^ m p t i else 1) * ((m p t i).factorial:ℤ)
termination_by h p t

theorem symmetry_eq (t : T) : symmetry p t=∏ i,symmetry p i ^ m p t i *((m p t i).factorial:ℤ) := by
  rw [symmetry]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : h p i<h p t
  · simp [hi]
  · simp [hi,m_child_zero p t i (Nat.le_of_not_lt hi)]

theorem symmetry_ne_zero (t : T) : symmetry p t ≠ 0 := by
  induction t using (measure (h p)).wf.induction with
  | h t ih =>
    rw [symmetry_eq]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply mul_ne_zero
    · by_cases hl : h p i<h p t
      · exact pow_ne_zero _ (ih i hl)
      · simp [m_child_zero p t i (Nat.le_of_not_lt hl)]
    · exact_mod_cast Nat.factorial_ne_zero (m p t i)

def A : Matrix T T ℤ := stageMatrix (m p)
def weight (a w : T) : ℤ :=
  ∏ i, if _hi : h p i<h p w then (∑ u,A p a u * weight u i)^m p w i else 1
termination_by h p w

def W : Matrix T T ℤ := Matrix.of (weight p)

theorem weight_eq (a w : T) : weight p a w =
    ∏ i,(∑ u,A p a u * weight p u i)^m p w i := by
  rw [weight]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : h p i<h p w
  · simp [hi]
  · simp [hi,m_child_zero p w i (Nat.le_of_not_lt hi)]
def B : Matrix T T ℤ := differenceMatrix (m p) * W p

theorem m_class_leaf (j : T) : m p (c p .leaf) j=0 :=
  mult_leaf q hq p j

theorem m_class_product (t u : FiniteRootedTree) (ht : (t ◂ u).order.val≤p+1) (j : T) :
    m p (c p (t ◂ u)) j = m p (c p t) j + if j=c p u then 1 else 0 := by
  have hp := mult_product q hq p (R:=ℤ) (by
    intro v n hn
    rw [Ordinary.reducedExponent_eq_of_lt q hq n (by unfold Ordinary.gridSize; omega)]) t u ht j 2
  apply (pow_right_strictMono₀ (show (1:ℤ)<2 by decide)).injective
  change (2:ℤ)^m p (c p (t ◂ u)) j = 2^(m p (c p t) j + if j=c p u then 1 else 0)
  rw [pow_add]
  by_cases he : j=c p u
  · simpa [m,c,he] using hp
  · simpa [m,c,he] using hp

theorem grade_class (t : FiniteRootedTree) (ht : t.order.val≤p+1) :
    grade p (c p t)=t.order.val := by
  induction t with
  | leaf => rw [grade_eq]; simp [weightedOrder,m_class_leaf]
  | butcherProduct t u iht ihu =>
    have ht' : t.order.val≤p+1 := by simp only [order,PNat.add_coe] at ht; omega
    have hu' : u.order.val≤p+1 := by simp only [order,PNat.add_coe] at ht; omega
    rw [grade_eq p (c p (t ◂ u))]
    unfold weightedOrder
    simp_rw [m_class_product p t u ht,Nat.mul_add,Finset.sum_add_distrib]
    rw [show (∑ i,grade p i * (if i=c p u then 1 else 0))=grade p (c p u) by
      simp [mul_ite]]
    have he := grade_eq p (c p t)
    unfold weightedOrder at he
    rw [iht ht'] at he
    rw [ihu hu']
    simp only [order,PNat.add_coe]
    omega

theorem phi_weight (t : FiniteRootedTree) (ht : t.order.val≤p+1) (a : T) :
    Φ t (A p) a=weight p a (c p t) := by
  induction t generalizing a with
  | leaf =>
    rw [weight_eq]
    simp [m_class_leaf]
  | butcherProduct t u iht ihu =>
    have ht' : t.order.val≤p+1 := by simp only [order,PNat.add_coe] at ht; omega
    have hu' : u.order.val≤p+1 := by simp only [order,PNat.add_coe] at ht; omega
    have hi (a : T) : Φ u (A p) a = weight p a (c p u) := by
      exact ihu hu' a
    simp only [Φ,Pi.mul_apply,Matrix.mulVec,dotProduct,iht ht' a,hi]
    rw [weight_eq p a (c p (t ◂ u)),weight_eq p a (c p t)]
    simp_rw [m_class_product p t u ht,pow_add,Finset.prod_mul_distrib]
    congr 1
    simp [pow_ite]

theorem transformed_tree_symmetry :
    ∀ w : T, (∀ t,t≠w → grade p w≤grade p t → B p t w=0) ∧
      B p w w=symmetry p w ∧ ∀ t,symmetry p t∣B p t w := by
  apply transformed_symmetry (m p) (grade p) (symmetry p) (m_injective p) (m_closed p)
    (grade_eq p) (grade_pos p) (symmetry_eq p) (W p) (B p) rfl
  exact weight_eq p

theorem tree_symmetry_factorization :
    letI : DecidableEq T := fun a b=>Classical.propDecidable (a=b)
    ∃ G : Matrix T T ℤ, B p=Matrix.diagonal (symmetry p)*G ∧ G.det=1 := by
  apply symmetry_factorization (B p) (grade p) (symmetry p) (symmetry_ne_zero p)
  · intro i
    exact (transformed_tree_symmetry p i).2.1
  · intro i j
    exact (transformed_tree_symmetry p j).1 i
  · intro i j
    exact (transformed_tree_symmetry p j).2.2 i

theorem stage_grade_zero (t u : T) (hh : grade p t≤grade p u) : A p t u=0 :=
  stageMatrix_rank (m p) (grade p) (grade_eq p) (m_injective p) (grade_pos p) t u hh


/-- Every weighted exponent vector paid by the cutoff is represented
by a tree, not just the coordinatewise subprofiles of existing trees. -/
theorem m_weighted_complete (a : T→ℕ) (ha : weightedOrder (grade p) a≤p) :
    ∃ t,m p t=a := by
  classical
  induction a using (measure (fun a : T→ℕ => ∑ i,a i)).wf.induction with
  | h a ih =>
    by_cases hz : ∀ i,a i=0
    · exact ⟨c p .leaf,funext fun i=>by rw [m_class_leaf,hz]⟩
    · push_neg at hz
      obtain ⟨i,hi⟩ := hz
      let a' (j : T) := if j=i then a j-1 else a j
      have haeq (j : T) : a j=a' j + if j=i then 1 else 0 := by
        by_cases hji : j=i
        · subst j; simp [a']; omega
        · simp [a',hji]
      have hs : (∑ j,a j)=(∑ j,a' j)+1 := by
        calc
          _ = ∑ j,(a' j + (if j=i then 1 else 0)) := Finset.sum_congr rfl (fun j _=>haeq j)
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      have hw : weightedOrder (grade p) a=weightedOrder (grade p) a'+grade p i := by
        unfold weightedOrder
        calc
          _ = ∑ j,grade p j * (a' j + (if j=i then 1 else 0)) :=
            Finset.sum_congr rfl (fun j _=>congrArg (grade p j * ·) (haeq j))
          _ = _ := by simp_rw [Nat.mul_add,Finset.sum_add_distrib]; simp [mul_ite]
      obtain ⟨t,ht⟩ := ih a' (show (∑ j,a' j)<∑ j,a j by omega) (by omega)
      let v := (rep q hq p t).val
      let u := (rep q hq p i).val
      have hv : c p v=t := classOf_rep q hq p t
      have hu : c p u=i := classOf_rep q hq p i
      have hvgrade : v.order.val=grade p t := by
        rw [←hv,grade_class p v (rep q hq p t).property]
      have hugrade : u.order.val=grade p i := by
        rw [←hu,grade_class p u (rep q hq p i).property]
      have hpaid : (v ◂ u).order.val≤p+1 := by
        simp only [order,PNat.add_coe,hvgrade,hugrade,grade_eq p t,ht]
        omega
      refine ⟨c p (v ◂ u),funext fun j=>?_⟩
      rw [m_class_product p v u hpaid,hv,hu,ht,←haeq]


end
end RKResearch.Certified.IntegerNewtonTree
