module

public import RKCert.ReviewedNative.NonsingularActiveStageFloor
public import Mathlib.Basic.Real.Basic

public section
open RKResearch Certified.NonsingularActiveStageFloor

example {A : Matrix (Fin 10) (Fin 10) ℝ} {b : Fin 10→ℝ} {g : ℝ}
    (h : HasOrder 8 A b) (t : A.IsLowerTriangular) (d : ∀ i,A i i=g) (live : g≠0) :
    ∀ i, ∃ j,b j≠0 ∧ Relation.ReflTransGen (fun v w:Fin 10=>v<w ∧ A w v≠0) i j :=
  all_ten_stage_order_eight h t (fun i e=>live ((d i).symm.trans e))

#print axioms RKResearch.Certified.TreeOrderAncestorRestriction.output
#print axioms RKResearch.Certified.NonsingularActiveStageFloor.active_floor_ring
#print axioms RKResearch.Certified.NonsingularActiveStageFloor.active_floor_field
#print axioms RKResearch.Certified.NonsingularActiveStageFloor.all_ten_stage_order_eight
