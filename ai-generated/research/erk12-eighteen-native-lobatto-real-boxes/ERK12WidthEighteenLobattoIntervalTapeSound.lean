module
public import ERK12WidthEighteenLobattoOmittedIntervals
public import ERK12WidthEighteenGaussIntervalPrimitiveTape

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals

open Polynomial GaussIntervals
noncomputable section

private theorem fold_box_factors_holds (box : Nat→ I) (z : Nat→ℝ) (xs : List Nat)
    (marks : ∀ i∈xs,Holds (box i) (z i))
    {p : List I} {q : List ℝ} (h : CoeffsHold p q) :
    CoeffsHold (xs.foldl (fun u j=>factor (box j) u) p)
      (xs.foldl (fun u j=>realFactor (z j) u) q) := by
  induction xs generalizing p q with
  | nil => exact h
  | cons a xs ih =>
    change CoeffsHold (xs.foldl _ (factor (box a) p)) (xs.foldl _ (realFactor (z a) q))
    exact ih (fun i hi=>marks i (List.mem_cons_of_mem _ hi)) (factor_holds (marks a (by simp)) h)

private theorem coeff_poly_fold_box_factors (z : Nat→ℝ) (xs : List Nat) (q : List ℝ) :
    coeffPoly (xs.foldl (fun u j=>realFactor (z j) u) q)=coeffPoly q*rootProduct z xs := by
  induction xs generalizing q with
  | nil => simp [rootProduct]
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,coeff_poly_real_factor,rootProduct,List.map_cons,List.prod_cons]
    ac_rfl

private theorem real_fold_box_factors_length (z : Nat→ℝ) (xs : List Nat) (q : List ℝ) :
    (xs.foldl (fun u j=>realFactor (z j) u) q).length=q.length+xs.length := by
  induction xs generalizing q with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,real_factor_length,List.length_cons]
    omega

/-- The very same requested factors and true receiver value are
bound to the exact interval program, for any box table supplied.
No root matching is assumed inside this arithmetic semantics. -/
theorem primitive60_box_holds (box : Nat→ I) (z : Nat→ℝ) (j : Nat) (xs : List Nat)
    (few : xs.length≤ 4)
    (target : Holds (box j) (z j))
    (marks : ∀ i∈xs,Holds (box i) (z i)) :
    Holds (primitive60Box box j xs) (60*(primitive (X*rootProduct z xs)).eval (z j)) := by
  let p := xs.foldl (fun u i=>factor (box i) u) [point 1]
  let q := xs.foldl (fun u i=>realFactor (z i) u) [1]
  have unit : Holds (point 1) 1 := by simpa only [Int.cast_one] using point_holds 1
  have pq : CoeffsHold p q := fold_box_factors_holds box z xs marks (.cons unit .nil)
  have qn : q.length=1+xs.length := real_fold_box_factors_length z xs [1]
  have size : p.length≤ 5 := by rw [pq.length_eq,qn]; omega
  have poly : coeffPoly q=rootProduct z xs := by
    change coeffPoly (xs.foldl (fun u i=>realFactor (z i) u) [1])=_
    rw [coeff_poly_fold_box_factors]
    simp [coeffPoly]
  have ok := primitive_horner_holds target pq size
  rw [poly] at ok
  exact ok

#print axioms primitive60_box_holds

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals
end
