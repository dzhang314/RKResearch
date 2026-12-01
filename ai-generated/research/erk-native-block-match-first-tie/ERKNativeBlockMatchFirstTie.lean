module
public import ERKNativeClockBlockLinearReads
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
variable {K : Type*} [Field K] {s : ℕ}
variable {c : Fin s→K} {U : Submodule K (Fin s→K)} {a : K} {w : Fin s→K}

/-- One actual row cannot make two independent nontrivial tests
out of previously clear scalar and head features. The old witnesses
remain exact on every earlier physical peer. Their discrepancies
at the new row offer a nontrivial combination clearing that row. -/
theorem blockMatch_nontrivial_pair_after_first_step
    (i : Fin s) (oldOne : blockMatch c 1 U a i.val) (oldHead : blockMatch c w U a i.val) :
    ∃ p q : K,(p≠0 ∨ q≠0) ∧
      blockMatch c (p • (1:Fin s→K)+q • w) U a (i.val+1) := by
  obtain ⟨u,hu,oldU⟩ := oldOne
  obtain ⟨v,hv,oldV⟩ := oldHead
  let p := v i-w i
  let q := -(u i-1)
  by_cases both : u i=1 ∧ v i=w i
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    rw [one_smul,zero_smul,add_zero]
    refine ⟨u,hu,fun j early atA=>?_⟩
    by_cases prev : j.val < i.val
    · exact oldU j prev atA
    · have ji : j=i := Fin.ext (by omega)
      rw [ji]
      exact both.1
  have nz : p≠0 ∨ q≠0 := by
    by_cases u0 : u i=1
    · exact Or.inl (sub_ne_zero.mpr (fun v0=>both ⟨u0,v0⟩))
    · exact Or.inr (neg_ne_zero.mpr (sub_ne_zero.mpr u0))
  refine ⟨p,q,nz,p • u+q • v,U.add_mem (U.smul_mem _ hu) (U.smul_mem _ hv),fun j early atA=>?_⟩
  by_cases prev : j.val < i.val
  · simp only [Pi.add_apply,Pi.smul_apply,oldU j prev atA,oldV j prev atA]
  · have ji : j=i := Fin.ext (by omega)
    rw [ji]
    simp only [p,q,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    ring

/-- Once an actual head feature fails but a nontrivial compatible
pair remains, the compatible pair gives a unique normalized
scalar/head line. The slope is allowed to be zero here. -/
theorem blockMatch_normalized_tie_from_loud_head {n : ℕ}
    (loud : ¬blockMatch c w U a n)
    (compatible : ∃ p q : K,(p≠0 ∨ q≠0) ∧ blockMatch c (p • (1:Fin s→K)+q • w) U a n) :
    ∃ z : K,blockMatch c (1-z • w) U a n := by
  obtain ⟨p,q,one,read⟩ := compatible
  have p0 : p≠0 := by
    intro z
    have q0 : q≠0 := one.resolve_left (fun no=>no z)
    rw [z,zero_smul,zero_add] at read
    exact loud ((blockMatch_nonzero_smul_read q0).mp read)
  have normalized := blockMatch_smul_read p⁻¹ read
  rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ p0,one_smul] at normalized
  refine ⟨-(p⁻¹*q),?_⟩
  rw [neg_smul,sub_neg_eq_add]
  exact normalized

#print axioms blockMatch_nontrivial_pair_after_first_step
#print axioms blockMatch_normalized_tie_from_loud_head
end RKCert.Endpoint
end
