module
public import ERK12WidthEighteenMinimumGradeSevenHeadModel
public import ERK12WidthEighteenMinimumPrefixMaskPayment
public import RKCert.ReviewedNative.NativeLiveCore
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape LiveCore
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem minimum_actual_sextic_head_polynomial_mem {r : ℕ}
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (p : K[X]) (degree : p.degree < ((r+1:ℕ):WithBot ℕ)) :
    weightedEval (nodes A) w p∈zeroSpace A 6 := by
  let C := diag (nodes A)
  have orbit := (clock_chain_le_iff (T:=C) (U:=U) (w:=w) (S:=zeroSpace A 6) (r+1)).mp Head.six.symm.le
  have into : chain C (⊥ : Submodule K (Fin 18→K)) w (r+1) ≤ zeroSpace A 6 :=
    (clock_chain_le_iff (r+1)).mpr ⟨bot_le,orbit.2⟩
  have mem : weightedEval (nodes A) w p∈weightedBand (nodes A) w (r+1) :=
    mem_weightedBand.mpr ⟨p,degree,rfl⟩
  rw [weightedBand_eq_actual_clock_chain] at mem
  exact into mem

/-- If an original degree-six input (scalar plus head) is exactly
matched by a genuine U core on the physical prefix, the nominal
degree-seven output and its actual F7 scalar alias are paid at once.
The matched core is arbitrary; no compressed order is used. -/
theorem minimum_actual_grade_seven_causal_trace
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (spread : treeSpace A 7=treeSpace A 6⊔(treeSpace A 6).map (diag (nodes A)))
    {inputStop outputStop : Fin 18} (step : outputStop.val ≤ inputStop.val+1)
    (f p : K[X]) (fd : f.natDegree ≤ 6) (pd : p.degree < ((r+1:ℕ):WithBot ℕ))
    (matched : ∃ u∈U,∀ i : Fin 18,i < inputStop →
      u i=f.eval (nodes A i)+p.eval (nodes A i)*w i) :
    ∃ G : K[X],G.natDegree ≤ 7 ∧ evalNodes A (G-primitive f)∈zeroSpace A 7 ∧
      ∃ W : K[X],W.natDegree ≤ r+1 ∧
        ∀ i : Fin 18,i < outputStop → ¬live U i →
          G.eval (nodes A i)+W.eval (nodes A i)*w i=0 := by
  obtain ⟨u,uU,matchAll⟩ := matched
  let g := weightedEval (nodes A) w p
  let d := (evalNodes A f+g)-u
  have g6 : g∈zeroSpace A 6 := minimum_actual_sextic_head_polynomial_mem Head p pd
  have u6 : u∈zeroSpace A 6 := zeroSpace_mono A (by decide : 5≤6) (Head.inside uU)
  have dE : d∈treeSpace A 6 := (treeSpace A 6).sub_mem
    ((treeSpace A 6).add_mem (evalNodes_mem_treeSpace A f fd) (zeroSpace_le_treeSpace A 6 g6))
    (zeroSpace_le_treeSpace A 6 u6)
  have outE : mat A d∈treeSpace A 7 := mat_treeSpace A 6 dE
  have paid : mat A d-evalNodes A (primitive f)∈zeroSpace A 7 := by
    have steps : mat A d-evalNodes A (primitive f)=
        (mat A (evalNodes A f)-evalNodes A (primitive f))+mat A (g-u) := by
      simp only [d,map_sub,map_add]
      abel
    rw [steps]
    exact (zeroSpace A 7).add_mem (primitive_defect A f fd)
      (mat_zeroSpace_charZero A 6 ((zeroSpace A 6).sub_mem g6 u6))
  obtain ⟨G,Gd,v,vU,W,Wd,representation,pure⟩ :=
    minimum_tree_seven_head_model ho Head spread outE
  have diff : evalNodes A (G-primitive f)∈zeroSpace A 7 := by
    rw [map_sub]
    have both := (zeroSpace A 7).sub_mem paid pure
    convert both using 1
    abel
  refine ⟨G,Gd,diff,W,Wd,fun i early outside=>?_⟩
  have zi : mat A d i=0 := by
    apply causal_mat strict i d
    intro j ji
    have before : j < inputStop := by
      change j.val < i.val at ji
      change i.val < outputStop.val at early
      change j.val < inputStop.val
      omega
    have read := matchAll j before
    change (evalNodes A f+g) j-u j=0
    rw [Pi.add_apply,evalNodes_apply,show g j=p.eval (nodes A j)*w j from weightedEval_apply _ _ _ _,
      ←read,sub_self]
  have equation := congrFun representation i
  change mat A d i=(evalNodes A G+v+weightedEval (nodes A) w W) i at equation
  have vz := val_eq_zero_of_not_live outside vU
  rw [zi,Pi.add_apply,Pi.add_apply,evalNodes_apply,vz,add_zero,weightedEval_apply] at equation
  exact equation.symm

#print axioms minimum_actual_sextic_head_polynomial_mem
#print axioms minimum_actual_grade_seven_causal_trace

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
