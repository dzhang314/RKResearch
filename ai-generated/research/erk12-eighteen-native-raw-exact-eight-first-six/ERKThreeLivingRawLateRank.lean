module
public import RKCert.ReviewedNative.GradedSeparation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K}

/-- If the pure quintic space is detected before r and the pure
sextic has at most one further dimension, one genuinely new pure
column first seen at r detects every late pure sextic at r. -/
theorem raw_prefix_late_sextic_detected_at_marker
    (f5 : finrank K (zeroSpace A 5)=5)
    (f6 : finrank K (zeroSpace A 6)≤6) {r : Fin (s+1)}
    (earlier : ∀ v∈zeroSpace A 5,(∀ j < r,v j=0) → v=0)
    {W : Fin (s+1)→K} (pureW : W∈zeroSpace A 6)
    (Wold : ∀ j < r,W j=0) (Wnew : W r≠0)
    {w : Fin (s+1)→K} (pure : w∈zeroSpace A 6)
    (old : ∀ j < r,w j=0) (atR : w r=0) :
    w=0 := by
  let L := K ∙ W
  have Wnz : W≠0 := fun h=>Wnew (congrFun h r)
  have Lsub : L≤zeroSpace A 6 := (Submodule.span_singleton_le_iff_mem ..).mpr pureW
  have before (v : Fin (s+1)→K) (hv : v∈L) (j : Fin (s+1)) (hj : j<r) : v j=0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    rw [←hc,Pi.smul_apply,Wold j hj,smul_zero]
  have noCommon : (zeroSpace A 5⊓L : Submodule K (Fin (s+1)→K))=⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨v5,vL⟩ := Submodule.mem_inf.mp hv
    rw [Submodule.mem_bot]
    exact earlier v v5 (fun j hj=>before v vL j hj)
  have line : finrank K L=1 := finrank_span_singleton Wnz
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (zeroSpace A 5) L
  rw [noCommon,finrank_bot,add_zero,f5,line] at dim
  have all : (zeroSpace A 5⊔L : Submodule K (Fin (s+1)→K))=zeroSpace A 6 := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le (zeroSpace_mono A (by decide)) Lsub)
    rw [dim]
    exact f6
  rw [←all] at pure
  obtain ⟨v,v5,u,uL,sum⟩ := Submodule.mem_sup.mp pure
  have v0 : v=0 := by
    apply earlier v v5
    intro i hi
    have h := congrFun sum i
    rw [Pi.add_apply,before u uL i hi,add_zero,old i hi] at h
    exact h
  have uR : u r=0 := by
    have h := congrFun sum r
    rw [v0,zero_add,atR] at h
    exact h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp uL
  have z : c*W r=0 := by rw [←smul_eq_mul,←Pi.smul_apply,hc,uR]
  have c0 : c=0 := (mul_eq_zero.mp z).resolve_right Wnew
  rw [←sum,v0,zero_add,←hc,c0,zero_smul]

#print axioms raw_prefix_late_sextic_detected_at_marker

end
end RKResearch.Certified.Graded
end
