module
public import RKCert.ReviewedNative.IntegerNewtonDifference
public import RKCert.ReviewedNative.LowerSetGrid

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonMatrix
open IntegerNewtonDifference
open scoped Matrix Classical BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- Integer binomial transform on root multiplicities. No units or
division are required. -/
def differenceMatrix (m : ι → ι → ℕ) : Matrix ι ι R :=
  fun t u => ∏ v,(-1:R)^(m t v-m u v) * ((m t v).choose (m u v):R)

/-- The canonical stage matrix is multiplicity times the signed
binomial transform, with both factors literally integral. -/
def stageMatrix (m : ι → ι → ℕ) : Matrix ι ι R :=
  fun t u => ∑ v, (m t v:R) * differenceMatrix m v u

theorem differenceMatrix_self (m : ι → ι → ℕ) (t : ι) :
    differenceMatrix (R:=R) m t t=1 := by simp [differenceMatrix]

theorem differenceMatrix_zero (m : ι → ι → ℕ) (t u : ι)
    (h : ∃ v,m t v<m u v) : differenceMatrix (R:=R) m t u=0 := by
  obtain ⟨v,hv⟩ := h
  unfold differenceMatrix
  exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt hv])

theorem differenceMatrix_rank (m : ι→ι→ℕ) (r : ι→ℕ)
    (hr : ∀ t,r t=1+weightedOrder r (m t)) (hm : Function.Injective m)
    (hpos : ∀ t,0<r t) (t u : ι) (hne : t≠u) (hle : r t≤r u) :
    differenceMatrix (R:=R) m t u=0 := by
  apply differenceMatrix_zero
  by_contra! hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show m u≠m t from fun h=>hne (hm h).symm)
  have hlt : weightedOrder r (m u)<weightedOrder r (m t) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact Nat.mul_le_mul_left _ (hn i)
    · exact ⟨i,Finset.mem_univ i,Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hn i) hi) (hpos i)⟩
  rw [hr t,hr u] at hle
  omega

theorem differenceMatrix_det (m : ι→ι→ℕ) (r : ι→ℕ)
    (hr : ∀ t,r t=1+weightedOrder r (m t)) (hm : Function.Injective m)
    (hpos : ∀ t,0<r t) :
    (differenceMatrix (R:=R) m).det=1 := by
  classical
  rw [LowerSetGrid.det_of_rank_support _ r (differenceMatrix_rank m r hr hm hpos)]
  simp [differenceMatrix_self]

theorem stageMatrix_rank (m : ι→ι→ℕ) (r : ι→ℕ)
    (hr : ∀ t,r t=1+weightedOrder r (m t)) (hm : Function.Injective m)
    (hpos : ∀ t,0<r t) (t u : ι) (hle : r t≤r u) :
    stageMatrix (R:=R) m t u=0 := by
  unfold stageMatrix
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : m t v=0
  · simp [hv]
  · have hsingle : r v*m t v≤weightedOrder r (m t) :=
      Finset.single_le_sum (f:=fun j=>r j*m t j) (fun j _=>Nat.zero_le _) (Finset.mem_univ v)
    have hvle : r v≤r v*m t v := by
      have h1 : 1≤m t v := Nat.pos_of_ne_zero hv
      simpa using Nat.mul_le_mul_left (r v) h1
    have hlt : r v<r t := by rw [hr t]; omega
    have hne : v≠u := by
      intro h
      rw [h] at hlt
      omega
    rw [differenceMatrix_rank m r hr hm hpos v u hne (hlt.le.trans hle),mul_zero]

/-- For a lower-closed family of exponent vectors, the finite matrix
transform is precisely the signed multivariate difference on a
monomial. -/
theorem differenceMatrix_monomial (m : ι→ι→ℕ)
    (hm : Function.Injective m) (hclosed : ∀ t (x : ι→ℕ), (∀ i,x i≤m t i)→∃ u,m u=x)
    (t : ι) (b : ι→ℕ) :
    (∑ u,differenceMatrix (R:=R) m t u * ∏ i,(m u i:R)^b i)=
      monomialDifference (R:=R) (m t) b := by
  classical
  let S : Finset ι := Finset.univ.filter (fun u=>∀ i,m u i≤m t i)
  have he : ∑ u∈S,differenceMatrix (R:=R) m t u * ∏ i,(m u i:R)^b i =
      ∑ u,differenceMatrix (R:=R) m t u * ∏ i,(m u i:R)^b i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro u _ hu
    have hn : ¬∀ i,m u i≤m t i := by simpa [S] using hu
    push_neg at hn
    rw [differenceMatrix_zero m t u hn,zero_mul]
  rw [←he,monomialDifference_signed]
  apply Finset.sum_bij (fun u hu (i:ι) => (⟨m u i,Nat.lt_succ_of_le ((Finset.mem_filter.mp (show u∈Finset.univ.filter (fun v=>∀ i,m v i≤m t i) from hu)).2 i)⟩ : Fin (m t i+1)))
  · intro u hu
    exact Finset.mem_univ _
  · intro u hu v hv h
    apply hm
    funext i
    exact congrArg Fin.val (congrFun h i)
  · intro x _
    obtain ⟨u,hu⟩ := hclosed t (fun i=>(x i).val) (fun i=>Nat.le_of_lt_succ (x i).isLt)
    have hus : u∈S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ u,?_⟩
      intro i
      rw [congrFun hu i]
      exact Nat.le_of_lt_succ (x i).isLt
    refine ⟨u,hus,?_⟩
    funext i
    apply Fin.ext
    exact congrFun hu i
  · intro u hu
    unfold differenceMatrix
    rw [←Finset.prod_mul_distrib]

/-- Linearity gives the complete weighted polynomial transform on a
lower-closed family, with the monomial bridge checked above. -/
theorem differenceMatrix_polynomial (m : ι→ι→ℕ)
    (hm : Function.Injective m) (hclosed : ∀ t (x : ι→ℕ), (∀ i,x i≤m t i)→∃ u,m u=x)
    (t : ι) (S : Finset (ι→ℕ)) (c : (ι→ℕ)→R) :
    (∑ u,differenceMatrix (R:=R) m t u *
      (∑ b∈S,c b * ∏ i,(m u i:R)^b i))=polynomialDifference (m t) S c := by
  classical
  unfold polynomialDifference
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [←differenceMatrix_monomial m hm hclosed t b,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Integral symmetry-lattice factorization from the grade zeros,
diagonal symmetry factors and divisibility. The remaining factor is
unimodular, even if its literal upper-triangular ordering is not chosen. -/
theorem symmetry_factorization (B : Matrix ι ι ℤ) (r : ι→ℕ) (σ : ι→ℤ)
    (hσ : ∀ i,σ i≠0) (hdiag : ∀ i,B i i=σ i)
    (hzero : ∀ i j,i≠j → r j≤r i → B i j=0)
    (hdiv : ∀ i j,σ i∣B i j) :
    ∃ G : Matrix ι ι ℤ,B=Matrix.diagonal σ*G ∧ G.det=1 := by
  classical
  choose g hg using hdiv
  let G : Matrix ι ι ℤ := g
  have he : B=Matrix.diagonal σ*G := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact hg i j
  have hGdiag (i : ι) : G i i=1 := by
    have h := hg i i
    rw [hdiag i] at h
    have e : σ i * G i i = σ i * 1 := by simpa [G] using h.symm
    exact mul_left_cancel₀ (hσ i) e
  have hGzero (i j : ι) (hne : i≠j) (hle : r j≤r i) : G i j=0 := by
    have h := hg i j
    rw [hzero i j hne hle] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hσ i)
  refine ⟨G,he,?_⟩
  rw [←Matrix.det_transpose,LowerSetGrid.det_of_rank_support _ r]
  · simp [hGdiag]
  · intro i j hij hle
    exact hGzero j i hij.symm hle

end
end RKResearch.Certified.IntegerNewtonMatrix
