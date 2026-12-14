module

public import RKCert.ReviewedNative.IntegerPolyGridObservation

@[expose] public section

namespace RKResearch.Certified.IntegerPolyRootReplay.GridObservation

/-- Read a scaled residual by a single scalar multiplication at each
node, without expanding the scaled coefficient list in a closed check. -/
def checkScaled (p q P quotient r : ZP) (k : Int) (nodes : List Int) : Bool :=
  nodes.all (fun z => decide
    (eval p z * eval q z - k * eval r z = eval P z * eval quotient z))

theorem checkScaled_eq_check (p q P quotient r : ZP) (k : Int) (nodes : List Int) :
    checkScaled p q P quotient r k nodes = check p q P quotient (scale k r) nodes := by
  simp only [checkScaled, check, eval_scale, Int.cast_id]

theorem checkScaled_append (p q P quotient r : ZP) (k : Int) (xs ys : List Int) :
    checkScaled p q P quotient r k (xs ++ ys) =
      (checkScaled p q P quotient r k xs && checkScaled p q P quotient r k ys) := by
  unfold checkScaled
  rw [List.all_append]

theorem eval_scaled_product_at_root {K : Type*} [CommRing K] {x : K}
    {p q P quotient r : ZP} {k : Int} {nodes : List Int} (root : eval P x = 0)
    (distinct : nodes.Nodup) (size_ok : budget p q P quotient r ≤ nodes.length)
    (paid : checkScaled p q P quotient r k nodes = true) :
    eval p x * eval q x = (k : K) * eval r x := by
  rw [checkScaled_eq_check] at paid
  have hb : budget p q P quotient (scale k r) ≤ nodes.length := by
    simpa only [budget, scale, List.length_map] using size_ok
  simpa only [eval_scale] using eval_product_at_root root distinct hb paid

end RKResearch.Certified.IntegerPolyRootReplay.GridObservation
