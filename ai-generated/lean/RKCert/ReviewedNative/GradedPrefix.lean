module
public import RKCert.ReviewedNative.GradedDefects
public import RKCert.ReviewedNative.StageRestriction
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! # Native triangular prefix restriction and exact physical receiver order -/
namespace RKResearch.Certified.Graded
open RKResearch FiniteRootedTree
open scoped FiniteRootedTree Matrix

section Semiring
variable {R : Type*} [CommSemiring R] {s k:ℕ}

/-- The actual leading submatrix, including an empty prefix if needed. -/
abbrev prefixMatrix (A:Matrix (Fin s) (Fin s) R) (hk:k≤s) : Matrix (Fin k) (Fin k) R :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

abbrev prefixRestrict (hk:k≤s) : (Fin s→R) →ₗ[R] (Fin k→R) :=
  LinearMap.funLeft R R (Fin.castLE hk)

@[simp] theorem prefixRestrict_apply (hk:k≤s) (v:Fin s→R) (i:Fin k) :
    prefixRestrict hk v i=v (Fin.castLE hk i) := rfl

private theorem after_prefix (hk : k ≤ s) {j : Fin s}
    (off : j ∉ Set.range (Fin.castLEEmb hk)) : k ≤ j.val := by
  change j ∉ Set.range (Fin.castLE hk) at off
  simpa only [Fin.range_castLE, Set.mem_ofPred_eq, not_lt] using off

theorem sum_prefix_zero_tail (hk:k≤s) (v:Fin s→R) (hz:∀j,k≤j.val→v j=0) :
    (∑ j:Fin k,v (Fin.castLE hk j))=∑ j:Fin s,v j :=
  Fintype.sum_of_injective _ (Fin.castLE_injective hk) _ _
    (fun j hj => hz j (after_prefix hk hj)) (fun _ => rfl)

theorem prefix_strict_lower {A:Matrix (Fin s) (Fin s) R}
    (strict:∀i j,i≤j→A i j=0) (hk:k≤s) :
    ∀i j:Fin k,i≤j→(prefixMatrix A hk) i j=0 :=
  fun i j h=>strict (Fin.castLE hk i) (Fin.castLE hk j) h

private theorem prefix_closed {A : Matrix (Fin s) (Fin s) R}
    (lower : ∀ i j, i < j → A i j = 0) (hk : k ≤ s) :
    ∀ i : Fin k, ∀ j ∉ Set.range (Fin.castLEEmb hk), A (Fin.castLE hk i) j = 0 :=
  fun i j hj => lower _ _ (show i.val < j.val from i.isLt.trans_le (after_prefix hk hj))

theorem prefix_mulVec_lower {A : Matrix (Fin s) (Fin s) R}
    (lower : ∀ i j, i < j → A i j = 0) (hk : k ≤ s) (v : Fin s → R) :
    prefixMatrix A hk *ᵥ prefixRestrict hk v = prefixRestrict hk (A *ᵥ v) :=
  StageRestriction.mulVec_principal _ (prefix_closed lower hk) v

theorem Φ_prefix_lower {A : Matrix (Fin s) (Fin s) R}
    (lower : ∀ i j, i < j → A i j = 0) (hk : k ≤ s) (t : FiniteRootedTree) :
    Φ t (prefixMatrix A hk) = prefixRestrict hk (Φ t A) :=
  StageRestriction.Φ_principal _ (prefix_closed lower hk) t

theorem prefix_mulVec {A:Matrix (Fin s) (Fin s) R}
    (strict:∀i j,i≤j→A i j=0) (hk:k≤s) (v:Fin s→R) :
    prefixMatrix A hk *ᵥ prefixRestrict hk v=prefixRestrict hk (A *ᵥ v) :=
  prefix_mulVec_lower (fun i j h => strict i j h.le) hk v

theorem Φ_prefix {A:Matrix (Fin s) (Fin s) R}
    (strict:∀i j,i≤j→A i j=0) (hk:k≤s) (t:FiniteRootedTree) :
    Φ t (prefixMatrix A hk)=prefixRestrict hk (Φ t A) :=
  Φ_prefix_lower (fun i j h => strict i j h.le) hk t

/-- Exact rooted output after removal of a zero-weight suffix, allowing a diagonal. -/
theorem scalar_prefix_lower {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (lower : ∀ i j, i < j → A i j = 0) (hk : k ≤ s)
    (zero : ∀ i, k ≤ i.val → b i = 0) (t : FiniteRootedTree) :
    (b ∘ Fin.castLE hk) ⬝ᵥ Φ t (prefixMatrix A hk) = b ⬝ᵥ Φ t A :=
  StageRestriction.scalar_principal _ (prefix_closed lower hk)
    b (fun i hi => zero i (after_prefix hk hi)) t

theorem normTree_prefix {A:Matrix (Fin s) (Fin s) R}
    (strict:∀i j,i≤j→A i j=0) (hk:k≤s) (t:FiniteRootedTree) :
    normTree (prefixMatrix A hk) t=prefixRestrict hk (normTree A t) := by
  rw [normTree,Φ_prefix strict hk,normTree,map_smul]

theorem Φ_smul {ι : Type*} [Fintype ι] (a:R) (A:Matrix ι ι R) (t:FiniteRootedTree) :
    Φ t (a•A)=a^((t.order:ℕ)-1) • Φ t A := by
  induction t with
  | leaf => simp
  | butcherProduct t b ihT ihB =>
    have ht := t.order.pos
    have hb := b.order.pos
    have p : (((t ◂ b).order):ℕ)-1=((t.order:ℕ)-1)+(1+((b.order:ℕ)-1)) := by
      simp only [order,PNat.add_coe];omega
    rw [Φ,Φ,ihT,ihB,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,p,pow_add,pow_add,pow_one]
    ext i
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ac_rfl

/-- Scaling all stage and output coefficients multiplies a raw rooted
read by the scalar to the order of the tree. -/
theorem dot_Φ_smul {ι : Type*} [Fintype ι] (a : R) (A : Matrix ι ι R)
    (b : ι → R) (t : FiniteRootedTree) :
    (a • b) ⬝ᵥ Φ t (a • A) = a^(t.order : ℕ) * (b ⬝ᵥ Φ t A) := by
  rw [Φ_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel t.order.pos]

end Semiring

section Ring
variable {R : Type*} [CommRing R] {s k:ℕ}

theorem zeroSpace_prefix {A:Matrix (Fin s) (Fin s) R}
    (strict:∀i j,i≤j→A i j=0) (hk:k≤s) (q:ℕ) :
    (zeroSpace A q).map (prefixRestrict hk)=zeroSpace (prefixMatrix A hk) q := by
  simp only [zeroSpace,Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨t,u,eq,ht,rfl⟩,rfl⟩
    exact ⟨t,u,eq,ht,by rw [map_sub,←normTree_prefix strict hk,←normTree_prefix strict hk]⟩
  · rintro ⟨t,u,eq,ht,rfl⟩
    exact ⟨_,⟨t,u,eq,ht,rfl⟩,by rw [map_sub,←normTree_prefix strict hk,←normTree_prefix strict hk]⟩

theorem rootStageResidual_mem {ι : Type*} [Fintype ι] (A:Matrix ι ι R)
    (t:FiniteRootedTree) : rootStageResidual A t∈zeroSpace A (t.order:ℕ) := by
  have e : (.leaf ◂ t).order=(clockTree (t.order:ℕ)).order := by
    apply PNat.eq
    simp [order,PNat.add_coe,Nat.add_comm]
  have ht : ((.leaf ◂ t).order:ℕ)≤(t.order:ℕ)+1 := by
    simp [order,PNat.add_coe,Nat.add_comm]
  have h:=normDiff_mem (j:=(t.order:ℕ)) A (.leaf ◂ t) (clockTree (t.order:ℕ)) e ht
  have f : normTree A (.leaf ◂ t)=(t.factorial:R) • (A*ᵥΦ t A) := by
    simp [normTree,forestFactorial,factorial]
  rw [f,normTree_clockTree] at h
  exact h

/-- The whole rescaled row satisfies the ordinary order conditions.
A chosen inverse suffices even over a commutative ring. -/
theorem scaled_row_hasOrder_of_clean {ι : Type*} [Fintype ι]
    {A : Matrix ι ι R} {i : ι} {q : ℕ} {a : R}
    (unit : a * nodes A i = 1) (clean : ∀ v ∈ zeroSpace A q, v i = 0) :
    HasOrder q (a • A) (a • A i) := by
  intro t ht
  have z : (t.factorial : R) * (A i ⬝ᵥ Φ t A) = (nodes A i)^(t.order : ℕ) :=
    sub_eq_zero.mp (clean _ (zeroSpace_mono A ht (rootStageResidual_mem A t)))
  rw [dot_Φ_smul, mul_left_comm, z, ← mul_pow, unit, one_pow]
end Ring

section Field
variable {K : Type*} [Field K] {s:ℕ}

/-- Order passes to a leading tableau if all omitted output weights vanish. -/
theorem hasOrder_prefix_of_suffix_zero {p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) {k : ℕ} (hk : k ≤ s)
    (zero : ∀ i, k ≤ i.val → b i = 0) :
    HasOrder p (prefixMatrix A hk) (b ∘ Fin.castLE hk) := by
  intro t ht
  rw [scalar_prefix_lower (fun i j h => ha i j h.le) hk zero t]
  exact ho t ht

/-- A nonzero clean receiver really carries the full native reviewed
order conditions on its rescaled leading tableau. -/
theorem exact_receiver_prefix_order {A:Matrix (Fin s) (Fin s) K}
    (strict:∀i j,i≤j→A i j=0) (i:Fin s) (q:ℕ)
    (nz:nodes A i≠0) (clean:∀v∈zeroSpace A q,v i=0) :
    HasOrder q
      ((nodes A i)⁻¹ • prefixMatrix A i.isLt.le) (fun j:Fin i.val=>(nodes A i)⁻¹*A i (Fin.castLE i.isLt.le j)) := by
  have h := scaled_row_hasOrder_of_clean (A := A) (i := i) (inv_mul_cancel₀ nz) clean
  have low (j k : Fin s) (le : j ≤ k) : ((nodes A i)⁻¹ • A) j k = 0 := by
    rw [Matrix.smul_apply, strict j k le, smul_zero]
  exact hasOrder_prefix_of_suffix_zero low h i.isLt.le (fun j hj => low i j hj)

end Field
end RKResearch.Certified.Graded
