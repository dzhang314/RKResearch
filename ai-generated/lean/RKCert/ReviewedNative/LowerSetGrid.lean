module
public import RKCert.ReviewedNative.CoverGrid

@[expose] public section
namespace RKResearch.Certified.LowerSetGrid
open scoped BigOperators Matrix Classical Polynomial
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

/-- A natural-number rank suffices for the usual triangular determinant
argument, without choosing an order among equal-rank indices. -/
theorem det_of_rank_support {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α R)
    (r : α → ℕ) (hM : ∀ i j, i ≠ j → r i ≤ r j → M i j = 0) :
    M.det = ∏ i,M i i := by
  classical
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm α)]
  · simp
  · intro σ _ hσ
    have hfind : ∃ i, σ i ≠ i ∧ r (σ i) ≤ r i := by
      by_contra! hn
      have hle (i : α) : r i ≤ r (σ i) := by
        by_cases he : σ i = i
        · rw [he]
        · exact (hn i he).le
      have hne : ∃ i, σ i ≠ i := by
        by_contra! hh
        exact hσ (Equiv.ext hh)
      obtain ⟨i,hi⟩ := hne
      have hlt : (∑ j,r j) < ∑ j,r (σ j) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ i,hn i hi⟩
      rw [Equiv.sum_comp σ r] at hlt
      exact (lt_irrefl _ hlt)
    obtain ⟨i,hi,hr⟩ := hfind
    have hz : (∏ j,M (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (hM _ _ hi hr)
    rw [hz,smul_zero]
  · simp

variable {ι : Type*} [Fintype ι] {q : ℕ}

def exponentRank (a : ι → Fin q) : ℕ := ∑ i,(a i).val

theorem exponentRank_strict {a b : ι → Fin q} (h : ∀ i, a i ≤ b i) (hne : a ≠ b) :
    exponentRank a < exponentRank b := by
  classical
  have hn : ∃ i, a i ≠ b i := by
    by_contra! hh
    exact hne (funext hh)
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_lt_sum (fun j _ => h j)
    ⟨i,Finset.mem_univ i,lt_of_le_of_ne (h i) (fun e => hi (Fin.ext e))⟩

def rawGrid (x : Fin q → R) (n : ℕ) : R := if hn : n<q then x ⟨n,hn⟩ else 0

def newtonPoly (x : Fin q → R) (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n, (X-C (rawGrid x j))

theorem newton_monic [Nontrivial R] (x : Fin q → R) (n : ℕ) :
    (newtonPoly x n).Monic := by
  unfold newtonPoly
  exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem newton_natDegree [Nontrivial R] (x : Fin q → R) (n : ℕ) :
    (newtonPoly x n).natDegree = n := by
  unfold newtonPoly
  rw [natDegree_prod_of_monic]
  · simp
  · exact fun _ _ => monic_X_sub_C _

theorem newton_eval (x : Fin q → R) (a : Fin q) (n : ℕ) :
    (newtonPoly x n).eval (x a) = ∏ j ∈ Finset.range n, (x a-rawGrid x j) := by
  simp [newtonPoly,eval_prod]

theorem newton_eval_eq_zero (x : Fin q → R) (a b : Fin q) (h : a < b) :
    (newtonPoly x b.val).eval (x a) = 0 := by
  rw [newton_eval]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
  simp [rawGrid,a.isLt]

theorem newton_eval_unit (x : Fin q → R) (a : Fin q)
    (hx : ∀ i j, i ≠ j → IsUnit (x j-x i)) :
    IsUnit ((newtonPoly x a.val).eval (x a)) := by
  rw [newton_eval,IsUnit.prod_iff]
  intro j hj
  have h := Finset.mem_range.mp hj
  have hjq : j < q := h.trans a.isLt
  simp only [rawGrid,dif_pos hjq]
  apply hx
  intro he
  have : j=a.val := congrArg Fin.val he
  omega

section LowerSet
variable [Nontrivial R]

/-- Monomial evaluation matrix on a finite lower set. -/
def gridMatrix (x : Fin q → R) (L : Finset (ι → Fin q)) : Matrix L L R :=
  fun a b => ∏ i,x (a.val i)^(b.val i).val

def newtonMatrix (x : Fin q → R) (L : Finset (ι → Fin q)) : Matrix L L R :=
  fun a b => ∏ i,(newtonPoly x (b.val i).val).eval (x (a.val i))

def basisChange (x : Fin q → R) (L : Finset (ι → Fin q)) : Matrix L L R :=
  fun a b => ∏ i,(newtonPoly x (b.val i).val).coeff (a.val i).val

theorem basisChange_diag (x : Fin q → R) (L : Finset (ι → Fin q)) (a : L) :
    basisChange x L a a = 1 := by
  change (∏ i,(newtonPoly x (a.val i).val).coeff (a.val i).val)=1
  apply Finset.prod_eq_one
  intro i _
  simpa only [newton_natDegree] using (newton_monic x (a.val i).val).coeff_natDegree

theorem basisChange_zero (x : Fin q → R) (L : Finset (ι → Fin q)) (a b : L)
    (h : ∃ i, b.val i < a.val i) : basisChange x L a b = 0 := by
  obtain ⟨i,hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply coeff_eq_zero_of_natDegree_lt
  rw [newton_natDegree]
  exact hi

set_option maxHeartbeats 400000 in
theorem basisChange_det (x : Fin q → R) (L : Finset (ι → Fin q)) :
    (basisChange x L).det = 1 := by
  classical
  have htr : ∀ a b : L, a ≠ b → exponentRank a.val ≤ exponentRank b.val →
      (basisChange x L).transpose a b = 0 := by
    intro a b hne hr
    change basisChange x L b a = 0
    apply basisChange_zero
    by_contra! h
    have hs := exponentRank_strict (fun i => h i) (fun e => hne (Subtype.ext e.symm))
    omega
  calc
    _ = (basisChange x L).transpose.det := (Matrix.det_transpose _).symm
    _ = ∏ a : L, (basisChange x L).transpose a a :=
      det_of_rank_support (α:=L) (M:= (basisChange x L).transpose) (fun a : L => exponentRank a.val) htr
    _ = 1 := by simp [Matrix.transpose_apply,basisChange_diag]

set_option maxHeartbeats 400000 in
theorem newtonMatrix_det_unit (x : Fin q → R) (L : Finset (ι → Fin q))
    (hx : ∀ i j, i ≠ j → IsUnit (x j-x i)) : IsUnit (newtonMatrix x L).det := by
  classical
  have htr : ∀ a b : L, a ≠ b → exponentRank a.val ≤ exponentRank b.val →
      newtonMatrix x L a b = 0 := by
    intro a b hne hr
    have hex : ∃ i, a.val i < b.val i := by
      by_contra! h
      have hs := exponentRank_strict (fun i => h i) (fun e => hne (Subtype.ext e.symm))
      omega
    obtain ⟨i,hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact newton_eval_eq_zero x (a.val i) (b.val i) hi
  have hdet : (newtonMatrix x L).det = ∏ a : L,newtonMatrix x L a a :=
    det_of_rank_support (α:=L) (M:=newtonMatrix x L) (fun a : L => exponentRank a.val) htr
  rw [hdet,IsUnit.prod_univ_iff]
  intro a
  change IsUnit (∏ i,(newtonPoly x (a.val i).val).eval (x (a.val i)))
  rw [IsUnit.prod_univ_iff]
  exact fun i => newton_eval_unit x (a.val i) hx

/-- A lower-set restriction of the monomial change-of-basis expansion
is exact because all omitted exponents have zero coefficient. -/
theorem grid_mul_basisChange (x : Fin q → R) (L : Finset (ι → Fin q))
    (hL : ∀ b ∈ L, ∀ a : ι → Fin q, (∀ i,a i ≤ b i) → a ∈ L) :
    gridMatrix x L * basisChange x L = newtonMatrix x L := by
  classical
  ext a b
  let f (c : ι → Fin q) := (∏ i,x (a.val i)^(c i).val) *
    (∏ i,(newtonPoly x (b.val i).val).coeff (c i).val)
  change (∑ c : L, f c.val) = _
  rw [←Finset.sum_subtype L (fun _ => Iff.rfl) f]
  have hzero (c : ι → Fin q) (hc : c ∉ L) : f c = 0 := by
    have hn : ∃ i,b.val i < c i := by
      by_contra! hh
      exact hc (hL b.val b.property c hh)
    obtain ⟨i,hi⟩ := hn
    have hz : (∏ j,(newtonPoly x (b.val j).val).coeff (c j).val) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply coeff_eq_zero_of_natDegree_lt
      rw [newton_natDegree]
      exact hi
    simp [f,hz]
  rw [Finset.sum_subset (Finset.subset_univ L) (fun c _ hc => hzero c hc)]
  change (∑ c : ι → Fin q, (∏ i,x (a.val i)^(c i).val) *
    (∏ i,(newtonPoly x (b.val i).val).coeff (c i).val)) = _
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : ι) (j : Fin q) => x (a.val i)^j.val *
    (newtonPoly x (b.val i).val).coeff j.val)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval_eq_sum_range' (n:=q) (by rw [newton_natDegree]; exact (b.val i).isLt),
    ←Fin.sum_univ_eq_sum_range]
  simp [mul_comm]

/-- The tensor grid restricted to any finite lower set is invertible
over every nonzero commutative ring with pairwise unit differences. -/
theorem lowerSet_grid_det_unit (x : Fin q → R) (L : Finset (ι → Fin q))
    (hx : ∀ i j, i ≠ j → IsUnit (x j-x i))
    (hL : ∀ b ∈ L, ∀ a : ι → Fin q, (∀ i,a i ≤ b i) → a ∈ L) :
    IsUnit (gridMatrix x L).det := by
  have h := Matrix.det_mul (gridMatrix x L) (basisChange x L)
  rw [grid_mul_basisChange x L hL,basisChange_det,mul_one] at h
  rw [←h]
  exact newtonMatrix_det_unit x L hx

/-- The indexed version of the lower-set theorem permits any
injective enumeration of the exponent vectors. -/
theorem indexed_grid_det_unit {U : Type*} [Fintype U] [DecidableEq U]
    (x : Fin q → R) (m : U → ι → Fin q) (hm : Function.Injective m)
    (hx : ∀ i j, i ≠ j → IsUnit (x j-x i))
    (hL : ∀ b : U, ∀ a : ι → Fin q,(∀ i,a i ≤ m b i) → ∃ t,m t = a) :
    IsUnit (Matrix.of (fun a b : U => ∏ i,x (m a i)^(m b i).val)).det := by
  classical
  let L := (Finset.univ : Finset U).image m
  have hLc : ∀ b ∈ L, ∀ a : ι → Fin q,(∀ i,a i ≤ b i) → a ∈ L := by
    intro b hb a ha
    obtain ⟨b',_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t,ht⟩ := hL b' a ha
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩
  let e' (u : U) : L := ⟨m u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩⟩
  have he' : Function.Bijective e' := by
    constructor
    · intro a b hab
      exact hm (congrArg Subtype.val hab)
    · intro a
      obtain ⟨b,_,hb⟩ := Finset.mem_image.mp a.property
      exact ⟨b,Subtype.ext hb⟩
  let e := Equiv.ofBijective e' he'
  have hh := lowerSet_grid_det_unit x L hx hLc
  have hdet := Matrix.det_submatrix_equiv_self e (gridMatrix x L)
  change (Matrix.of (fun a b : U => ∏ i,x (m a i)^(m b i).val)).det =
      (gridMatrix x L).det at hdet
  rw [hdet]
  exact hh

end LowerSet

end
end RKResearch.Certified.LowerSetGrid
