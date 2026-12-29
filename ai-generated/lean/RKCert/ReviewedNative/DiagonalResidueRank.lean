module
public import RKCert.ReviewedNative.IdealPrefixReduction
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace RKResearch.Certified.DiagonalResidueRank
open IdealPrefixReduction Module
open scoped Classical BigOperators Pointwise
noncomputable section
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι]

/-- A coordinate survives intrinsic reduction precisely when its
annihilator is contained in the chosen maximal ideal. -/
abbrev live (J : Ideal R) (a : ι→R) := {i : ι // ∀ x : R,x*a i=0 → x∈J}

local instance (J : Ideal R) (a : ι→R) : Fintype (live J a) := Fintype.ofFinite _

theorem coeff_mem_ideal (J : Ideal R) {v : ι→R}
    (hv : v∈J • (⊤ : Submodule R (ι→R))) (i : ι) : v i∈J := by
  let f : (ι→R) →ₗ[R] R := LinearMap.proj i
  have hle : (J • (⊤ : Submodule R (ι→R))).map f ≤ J := by
    rw [Submodule.map_smul'']
    apply Submodule.smul_le.mpr
    intro r hr x hx
    exact J.mul_mem_right x hr
  exact hle ⟨v,hv,rfl⟩

theorem lift_ideal_multiple (J : Ideal R) (F : (ι→R) →ₗ[R] M)
    (hf : Function.Surjective F) {v : M} (hv : v∈J • (⊤ : Submodule R M)) :
    ∃ y : ι→R,y∈J • (⊤ : Submodule R (ι→R)) ∧ F y=v := by
  have he : (J • (⊤ : Submodule R (ι→R))).map F = J • (⊤ : Submodule R M) := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hf]
  rw [←he] at hv
  exact hv

variable (J : Ideal R) [J.IsMaximal]
noncomputable local instance : Field (R ⧸ J) := Ideal.Quotient.field _

def residueRow (F : (ι→R) →ₗ[R] M) (i : ι) : Q J M :=
  reduce J (F (Pi.single i 1))

theorem dead_row (a : ι→R) (F : (ι→R) →ₗ[R] M)
    (hker : ∀ x,F x=0 ↔ ∀ i,x i*a i=0)
    (i : ι) (hi : ¬∀ x : R,x*a i=0→x∈J) :
    residueRow J F i=0 := by
  push_neg at hi
  obtain ⟨r,hr,hn⟩ := hi
  have hz : F (r • Pi.single i 1)=0 := by
    apply (hker _).mpr
    intro j
    by_cases hj : j=i
    · subst j; simpa using hr
    · simp [Pi.single_eq_of_ne hj]
  have hs : Ideal.Quotient.mk J r • residueRow J F i=0 := by
    change reduce J (r • F (Pi.single i 1))=0
    rw [←map_smul,hz,map_zero]
  have hne : Ideal.Quotient.mk J r≠0 := by
    intro h; exact hn (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact (smul_eq_zero.mp hs).resolve_left hne

theorem live_span (a : ι→R) (F : (ι→R) →ₗ[R] M)
    (hf : Function.Surjective F) (hker : ∀ x,F x=0 ↔ ∀ i,x i*a i=0) :
    Submodule.span (R ⧸ J) (Set.range (fun i : live J a=>residueRow J F i.val))=⊤ := by
  let S := Submodule.span (R ⧸ J) (Set.range (fun i : live J a=>residueRow J F i.val))
  have hm (i : ι) : residueRow J F i∈S := by
    by_cases hl : ∀ x : R,x*a i=0→x∈J
    · exact Submodule.subset_span ⟨⟨i,hl⟩,rfl⟩
    · rw [dead_row J a F hker i hl]; exact S.zero_mem
  apply top_unique
  intro z _
  obtain ⟨v,rfl⟩ := reduce_surjective J z
  obtain ⟨x,rfl⟩ := hf v
  have hx : x=∑ i,x i • Pi.single i 1 := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,mul_ite]
  change reduce J (F x)∈S
  rw [hx,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,map_smul]
  exact S.smul_mem (Ideal.Quotient.mk J (x i)) (hm i)

theorem live_independent (a : ι→R) (F : (ι→R) →ₗ[R] M)
    (hf : Function.Surjective F) (hker : ∀ x,F x=0 ↔ ∀ i,x i*a i=0) :
    LinearIndependent (R ⧸ J) (fun i : live J a=>residueRow J F i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  choose c hc using fun j=>Ideal.Quotient.mk_surjective (b j)
  let x : ι→R := ∑ j : live J a,c j • Pi.single j.val 1
  have hx : reduce J (F x)=0 := by
    simp only [x,map_sum,map_smul]
    convert hb using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [←hc j]
    rfl
  have hmem : F x∈J • (⊤ : Submodule R M) :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨y,hy,he⟩ := lift_ideal_multiple J F hf hmem
  have hz : F (x-y)=0 := by rw [map_sub,he,sub_self]
  have hxy : x i.val-y i.val∈J := i.property _ ((hker _).mp hz i.val)
  have hxi : x i.val∈J := by
    have heq : (x i.val-y i.val)+y i.val=x i.val := sub_add_cancel _ _
    rw [←heq]
    exact J.add_mem hxy (coeff_mem_ideal J hy i.val)
  have hcoord : x i.val=c i := by
    unfold x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hn : i.val≠j.val := fun h=>hji (Subtype.ext h.symm)
      simp [hn]
    · simp
  rw [hcoord] at hxi
  rw [←hc i]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hxi

/-- Intrinsic residue dimension of a module with diagonal presentation;
applies even when the cyclic summands are not free. -/
theorem finrank_live (a : ι→R) (F : (ι→R) →ₗ[R] M)
    (hf : Function.Surjective F) (hker : ∀ x,F x=0 ↔ ∀ i,x i*a i=0) :
    finrank (R ⧸ J) (Q J M)=Nat.card (live J a) := by
  let v : live J a → Q J M := fun i=>residueRow J F i.val
  let b := Basis.mk (live_independent J a F hf hker)
    (by rw [live_span J a F hf hker])
  rw [Nat.card_eq_fintype_card]
  exact finrank_eq_card_basis b

end
end RKResearch.Certified.DiagonalResidueRank
