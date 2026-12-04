module

public import RKCert.ReviewedNative.GradedCoordinatePivots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! A rank-four subspace cannot have a nonzero five-coordinate determinant.
Not even distinctness of the five sites or nonvanishing of their normalizing
factors is required for this necessary condition. -/
namespace RKResearch.Certified.Graded.FiveCoordinate
open Module
open scoped Matrix
variable {K I : Type*} [Field K] [Fintype I]

def sample (site : Fin 5→I) (scale : Fin 5→K) (x : Fin 5→I→K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of (fun i j=>scale i*x j (site i))

def appendColumn (x : Fin 4→I→K) (z : I→K) : Fin 5→I→K := Fin.lastCases z x

theorem det_zero (V : Submodule K (I→K)) (cap : finrank K V≤4) (site : Fin 5→I) (scale : Fin 5→K)
    (x : Fin 5→I→K) (paid : ∀j,x j∈V) : (sample site scale x).det=0:=by
  let f : V→ₗ[K](Fin 5→K) :=
    {toFun:=fun v i=>scale i*v.val (site i)
     map_add':=by intro u v;funext i;exact mul_add _ _ _
     map_smul':=by intro t v;funext i;change scale i*(t*v.val (site i))=t*(scale i*v.val (site i));ring}
  let xV : Fin 5→V:=fun j=>⟨x j,paid j⟩
  by_contra h
  have ind : LinearIndependent K (f ∘ xV):=Matrix.linearIndependent_cols_of_det_ne_zero h
  have bound:=(LinearIndependent.of_comp f ind).fintype_card_le_finrank
  change 5≤finrank K V at bound
  omega

theorem det_zero_augmented (V : Submodule K (I→K)) (cap : finrank K V≤4) (site : Fin 5→I)
    (scale : Fin 5→K) (x : Fin 4→I→K) (z : I→K) (paid : ∀j,x j∈V) (square : z∈V) :
    (sample site scale (appendColumn x z)).det=0:=by
  apply det_zero V cap
  intro j
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simpa only [appendColumn,Fin.lastCases_last] using square
  · simpa only [appendColumn,Fin.lastCases_castSucc] using paid k

end RKResearch.Certified.Graded.FiveCoordinate
