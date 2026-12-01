module
public import ERK12WidthEighteenGaussIntervalPrimitiveNorm

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

open Polynomial
noncomputable section

/-- The product selected by a tape, independently of its interval
semantics or whether the indices are distinct. -/
def rootProduct (z : Nat→ℝ) (xs : List Nat) : ℝ[X] :=
  (xs.map (fun j=>X-C (z j))).prod

private theorem fold_factors_holds (z : Nat→ℝ) (xs : List Nat)
    (marks : ∀ i∈xs,Holds (root i) (z i))
    {p : List I} {q : List ℝ} (h : CoeffsHold p q) :
    CoeffsHold (xs.foldl (fun u j=>factor (root j) u) p)
      (xs.foldl (fun u j=>realFactor (z j) u) q) := by
  induction xs generalizing p q with
  | nil => exact h
  | cons a xs ih =>
    change CoeffsHold (xs.foldl _ (factor (root a) p)) (xs.foldl _ (realFactor (z a) q))
    exact ih (fun i hi=>marks i (List.mem_cons_of_mem _ hi)) (factor_holds (marks a (by simp)) h)

private theorem coeff_poly_fold_factors (z : Nat→ℝ) (xs : List Nat) (q : List ℝ) :
    coeffPoly (xs.foldl (fun u j=>realFactor (z j) u) q)=coeffPoly q*rootProduct z xs := by
  induction xs generalizing q with
  | nil => simp [rootProduct]
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,coeff_poly_real_factor,rootProduct,List.map_cons,List.prod_cons]
    ac_rfl

private theorem real_fold_factors_length (z : Nat→ℝ) (xs : List Nat) (q : List ℝ) :
    (xs.foldl (fun u j=>realFactor (z j) u) q).length=q.length+xs.length := by
  induction xs generalizing q with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,real_factor_length,List.length_cons]
    omega

/-- Analytic enclosure of sixty times the original scalar
primitive, using the original fixed integer program unchanged. -/
theorem primitive60_holds (z : Nat→ℝ) (j : Nat) (xs : List Nat)
    (few : xs.length≤4)
    (target : Holds (root j) (z j))
    (marks : ∀ i∈xs,Holds (root i) (z i)) :
    Holds (primitive60 j xs) (60*(primitive (X*rootProduct z xs)).eval (z j)) := by
  let p := xs.foldl (fun u i=>factor (root i) u) [point 1]
  let q := xs.foldl (fun u i=>realFactor (z i) u) [1]
  have unit : Holds (point 1) 1 := by simpa only [Int.cast_one] using point_holds 1
  have pq : CoeffsHold p q := fold_factors_holds z xs marks (.cons unit .nil)
  have qn : q.length=1+xs.length := real_fold_factors_length z xs [1]
  have size : p.length≤5 := by rw [pq.length_eq,qn]; omega
  have poly : coeffPoly q=rootProduct z xs := by
    change coeffPoly (xs.foldl (fun u i=>realFactor (z i) u) [1])=_
    rw [coeff_poly_fold_factors]
    simp [coeffPoly]
  have ok := primitive_horner_holds target pq size
  rw [poly] at ok
  exact ok

#print axioms primitive60_holds

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
end
