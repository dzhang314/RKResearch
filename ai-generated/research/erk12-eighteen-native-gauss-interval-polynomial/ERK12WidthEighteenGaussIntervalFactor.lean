module
public import ERK12WidthEighteenGaussIntervalSound
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

open Polynomial
noncomputable section

/-- The interval tape encloses each entry of a real coefficient list. -/
inductive CoeffsHold : List I → List ℝ → Prop where
  | nil : CoeffsHold [] []
  | cons {a : I} {x : ℝ} {p : List I} {q : List ℝ} :
      Holds a x → CoeffsHold p q → CoeffsHold (a::p) (x::q)

def coeffPoly : List ℝ → ℝ[X]
  | [] => 0
  | a::p => C a + X*coeffPoly p

def realFactor (x : ℝ) (p : List ℝ) : List ℝ :=
  (0::p).zipWith (·+·) (p.map (fun a=>-x*a)++[0])

theorem CoeffsHold.length_eq {p : List I} {q : List ℝ} (h : CoeffsHold p q) :
    p.length=q.length := by
  induction h with
  | nil => rfl
  | cons hh ht ih => simp only [List.length_cons,ih]

theorem CoeffsHold.append {p r : List I} {q s : List ℝ}
    (h : CoeffsHold p q) (k : CoeffsHold r s) :
    CoeffsHold (p++r) (q++s) := by
  induction h with
  | nil => exact k
  | cons hh ht ih => exact .cons hh ih

theorem CoeffsHold.map_mul {a : I} {x : ℝ} (ha : Holds a x)
    {p : List I} {q : List ℝ} (h : CoeffsHold p q) :
    CoeffsHold (p.map (mul a)) (q.map (fun b=>x*b)) := by
  induction h with
  | nil => exact .nil
  | cons hh ht ih => exact .cons (mul_holds ha hh) ih

theorem CoeffsHold.zip_add {p r : List I} {q s : List ℝ}
    (h : CoeffsHold p q) (k : CoeffsHold r s) :
    CoeffsHold (p.zipWith add r) (q.zipWith (·+·) s) := by
  induction h generalizing r s with
  | nil =>
    cases k <;> exact .nil
  | cons hh ht ih =>
    cases k with
    | nil => exact .nil
    | cons kh kt => exact .cons (add_holds hh kh) (ih kt)

private theorem coeff_poly_map (x : ℝ) (p : List ℝ) :
    coeffPoly (p.map (fun a=>x*a))=C x*coeffPoly p := by
  induction p with
  | nil => simp only [List.map_nil,coeffPoly,mul_zero]
  | cons a p ih =>
    simp only [List.map_cons,coeffPoly,ih,map_mul]
    ring

private theorem coeff_poly_append_zero (p : List ℝ) :
    coeffPoly (p++[0])=coeffPoly p := by
  induction p with
  | nil => simp only [List.nil_append,coeffPoly,map_zero,mul_zero,add_zero]
  | cons a p ih => simp only [List.cons_append,coeffPoly,ih]

private theorem coeff_poly_zip_add (p q : List ℝ) (same : p.length=q.length) :
    coeffPoly (p.zipWith (·+·) q)=coeffPoly p+coeffPoly q := by
  induction p generalizing q with
  | nil =>
    have eq : q=[] := List.length_eq_zero_iff.mp same.symm
    subst q
    simp only [List.zipWith,coeffPoly,add_zero]
  | cons a p ih =>
    cases q with
    | nil => simp at same
    | cons b q =>
      have tail : p.length=q.length := Nat.succ.inj same
      change coeffPoly ((a+b)::p.zipWith (·+·) q)=coeffPoly (a::p)+coeffPoly (b::q)
      simp only [coeffPoly,ih q tail,map_add]
      ring

theorem real_factor_length (x : ℝ) (p : List ℝ) :
    (realFactor x p).length=p.length+1 := by
  simp [realFactor,List.length_zipWith]

theorem coeff_poly_real_factor (x : ℝ) (p : List ℝ) :
    coeffPoly (realFactor x p)=(X-C x)*coeffPoly p := by
  have h : (0::p).length=(p.map (fun a=>-x*a)++[0]).length := by simp
  rw [realFactor,coeff_poly_zip_add _ _ h,coeff_poly_append_zero,coeff_poly_map]
  simp only [coeffPoly,map_zero,zero_add,map_neg]
  ring

theorem factor_holds {a : I} {x : ℝ} (ha : Holds a x)
    {p : List I} {q : List ℝ} (h : CoeffsHold p q) :
    CoeffsHold (factor a p) (realFactor x q) := by
  unfold factor realFactor
  have h0 : Holds (point 0) 0 := by simpa only [Int.cast_zero] using point_holds 0
  exact (CoeffsHold.cons h0 h).zip_add
    ((h.map_mul (neg_holds ha)).append (.cons h0 .nil))

theorem eval_holds {a : I} {x : ℝ} (ha : Holds a x)
    {p : List I} {q : List ℝ} (h : CoeffsHold p q) :
    Holds (GaussIntervals.eval a p) ((coeffPoly q).eval x) := by
  induction h with
  | nil => simpa only [GaussIntervals.eval,List.foldr_nil,coeffPoly,eval_zero,Int.cast_zero]
      using point_holds 0
  | cons hh ht ih =>
    simp only [GaussIntervals.eval,List.foldr_cons,coeffPoly,eval_add,eval_mul,eval_C,eval_X]
    exact add_holds hh (mul_holds ha ih)

#print axioms factor_holds
#print axioms coeff_poly_real_factor
#print axioms eval_holds

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
end
