module

public import RKCert.NodalHermiteRank

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! In the first-unmatched-block argument the labels need only be a type
with equality. In particular, the pair of numerical values must not
be encoded by casting integer indices into a field of small characteristic. -/

namespace RKResearch.Certified.Graded.LabelMismatch

open RKCert.Endpoint
open scoped Classical

noncomputable section

variable {K α : Type*} [Field K] {s : ℕ}

def labelMask (c : Fin s → α) (a : α) (v : Fin s → K) : Fin s → K :=
  fun i => if c i=a then v i else 0

def LabelMaskInvariant (c : Fin s → α) (U : Submodule K (Fin s → K)) : Prop :=
  ∀ a v, v∈U → labelMask c a v∈U

def labelBlockMatch (c : Fin s → α) (v : Fin s → K) (U : Submodule K (Fin s → K))
    (a : α) (n : ℕ) : Prop :=
  ∃ w∈U, ∀ i : Fin s, i.val<n → c i=a → w i=v i

/-- The first failure of a global chronological match is a genuine failure
in its own numerical block. One mask patches an alleged matching last block. -/
theorem first_unmatched_label_block (c : Fin s → α) (z : Fin s → K) (U : Submodule K (Fin s → K))
    (hU : LabelMaskInvariant c U) (hout : z∉U) :
    ∃ (k : Fin s) (w : Fin s → K), w∈U ∧ (∀ i : Fin s, i<k → w i=z i) ∧
      ¬ labelBlockMatch c z U (c k) (k.val+1) := by
  classical
  let M (n : ℕ) := ∃ w∈U, ∀i : Fin s, i.val<n → w i=z i
  have hex : ∃ n : ℕ, ¬M n := by
    refine ⟨s,fun ⟨w,hw,he⟩ => hout ?_⟩
    have eq : w=z := funext (fun i => he i i.isLt)
    rwa [← eq]
  let n := Nat.find hex
  have hn : ¬M n := Nat.find_spec hex
  have ns : n≤s := by
    apply Nat.find_min' hex
    rintro ⟨w,hw,he⟩
    have eq : w=z := funext (fun i => he i i.isLt)
    exact hout (eq ▸ hw)
  have hnpos : 0<n := by
    by_contra! hn0
    have he : n=0 := by omega
    apply hn
    exact ⟨0,U.zero_mem,fun i hi => False.elim (by omega)⟩
  let k : Fin s := ⟨n-1,by omega⟩
  have hk : k.val+1=n := by dsimp [k]; omega
  obtain ⟨w,hw,hwk⟩ := (not_not.mp (Nat.find_min hex (by omega : k.val<n)) : M k.val)
  refine ⟨k,w,hw,hwk,fun ⟨t,ht,htk⟩ => hn ?_⟩
  let y := w + labelMask c (c k) (t-w)
  refine ⟨y,U.add_mem hw (hU _ _ (U.sub_mem ht hw)),?_⟩
  intro i hi
  by_cases hn' : c i=c k
  · simp [y,labelMask,hn',htk i (by omega) hn']
  · have hp : i.val<k.val := by
      by_contra! hp
      have hi' : i=k := Fin.ext (by omega)
      exact hn' (congrArg c hi')
    simp [y,labelMask,hn',hwk i hp]

theorem joint_label_mask_eq (c v : Fin s → K) (a b : K) (w : Fin s → K) :
    labelMask (fun i => (c i,v i)) (a,b) w = blockMask v b (blockMask c a w) := by
  ext i
  by_cases hc : c i=a <;> by_cases hv : v i=b <;> simp [labelMask,blockMask,hc,hv]

theorem joint_label_mask_invariant {c v : Fin s → K} {U : Submodule K (Fin s → K)}
    (hC : MaskInvariant c U) (hV : MaskInvariant v U) :
    LabelMaskInvariant (fun i => (c i,v i)) U := by
  rintro ⟨a,b⟩ x hx
  rw [joint_label_mask_eq]
  exact hV b _ (hC a _ hx)

/-- No restriction on the total number of joint labels is needed,
even if the coefficient field is finite. -/
theorem first_unmatched_joint_label (c v z : Fin s → K) (U : Submodule K (Fin s → K))
    (hC : MaskInvariant c U) (hV : MaskInvariant v U) (hout : z∉U) :
    ∃ (k : Fin s) (w : Fin s → K), w∈U ∧ (∀ i : Fin s, i<k → w i=z i) ∧
      ¬ labelBlockMatch (fun i => (c i,v i)) z U (c k,v k) (k.val+1) :=
  first_unmatched_label_block _ _ _ (joint_label_mask_invariant hC hV) hout

end
end RKResearch.Certified.Graded.LabelMismatch
