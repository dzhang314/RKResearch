module

public import AttachRead
public import ContextCore
public import FrontReal
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open ERK12Native.Root
open scoped Matrix

set_option maxRecDepth 15000
set_option maxHeartbeats 500000

theorem rootAt_real {v s : ℝ} (hv : ev v rootPoly=0) (hs : s^2=sSq v) : RootAt v s := by
  refine ⟨hv,?_,?_⟩
  · have hd : (s2Den:ℝ)≠0 := by exact_mod_cast (Int.ne_of_gt scales.2.2.1)
    change s^2=ev v s2Num/(s2Den:ℝ) at hs
    calc
      ev v s2Num=s^2*(s2Den:ℝ) := ((eq_div_iff hd).mp hs).symm
      _ = (s2Den:ℝ)*s*s := by ring
  · intro n hn
    exact_mod_cast hn

def lastTag (i : Fin 20) : Fin 29 := ⟨9+i.val,by have := i.isLt; omega⟩

def rawSplit : Fin 9 ⊕ Fin 20 ≃ Fin 29 where
  toFun := Sum.elim firstTag lastTag
  invFun := fun i => if h : i.val<9 then Sum.inl ⟨i.val,h⟩
    else Sum.inr ⟨i.val-9,by have := i.isLt; omega⟩
  left_inv := by
    intro i
    cases i with
    | inl j =>
      have ht : (Sum.elim firstTag lastTag (Sum.inl j)).val<9 := j.isLt
      dsimp only
      rw [dite_eq_left ht]
      rfl
    | inr j =>
      have hn : ¬(Sum.elim firstTag lastTag (Sum.inr j)).val<9 := by
        change ¬9+j.val<9
        omega
      dsimp only
      rw [dite_eq_right hn]
      congr 1
      apply Fin.ext
      change (9+j.val)-9=j.val
      omega
  right_inv := by
    intro j
    by_cases h : j.val<9
    · simp only [dite_eq_left h,Sum.elim_inl,firstTag]
    · simp only [dite_eq_right h,Sum.elim_inr,lastTag]
      apply Fin.ext
      simp only
      omega

theorem split_left (i : Fin 9) : rawSplit (.inl i)=firstTag i := Fin.ext rfl
theorem split_right (i : Fin 20) : rawSplit (.inr i)=lastTag i := Fin.ext rfl

noncomputable def C (v s : ℝ) (i : Fin 20) : ℝ := (rawClock i.val).value v s
noncomputable def W (v s : ℝ) (i : Fin 20) : ℝ := (tailWeight i.val).value v s
noncomputable def T (v s : ℝ) : Matrix (Fin 20) (Fin 20) ℝ :=
  fun i j=>(tail i.val j.val).value v s
noncomputable def B (v s : ℝ) : Matrix (Fin 20) (Fin 9) ℝ :=
  fun i j=>(sourceRow (9+i.val) j.val).value v s

noncomputable def D : Matrix (Fin 5) (Fin 9) ℝ := fun k j=>(headD k.val j.val:ℝ)/2
noncomputable def E (v s : ℝ) : Matrix (Fin 20) (Fin 5) ℝ := fun i k=>C v s i^k.val
noncomputable def I (v s : ℝ) : Matrix (Fin 20) (Fin 5) ℝ :=
  fun i k=>C v s i^(k.val+1)/(k.val+1:ℕ)
noncomputable def U (v s : ℝ) : Matrix (Fin 20) (Fin 5) ℝ :=
  fun i k=>((packet i.val).val k.val).value v s

theorem actual_raw_clock (v s : ℝ) (i : Fin 20) :
    (RawFold.rawA v s *ᵥ 1) (lastTag i)=C v s i := by
  have h := congrFun (RawFold.mulVec_pull v s (1 : Fin 21→ℝ)) (lastTag i)
  rw [show (1 : Fin 21→ℝ) ∘ labelFin=1 by rfl,Function.comp_apply,
    Physical.actual_clock] at h
  exact h

end ERK12Native.Attach
#print axioms ERK12Native.Attach.rootAt_real
