module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityClock
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

@[expose] public section

/-! Homogenize only the sum/product triangle, retaining the original
integer diagonal lists. Read a reciprocal-diagonal slice directly at
index cap-r; no expanded bivariate polynomial or division. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay KroneckerSource

def scaleTriangleRow (d : ℕ) (D : ℤ) : List ZP→List ZP
  | []=>[]
  | p::q=>IntegerPolyRootReplay.scale (D^d) p::scaleTriangleRow (d-1) D q

def scaleTriangle (d : ℕ) (D : ℤ) : List (List ZP)→List (List ZP)
  | []=>[]
  | p::q=>scaleTriangleRow d D p::scaleTriangle (d-1) D q

variable {R : Type*} [CommRing R]

private theorem scale_triangle_power (D : R) (d : ℕ) (pos : 1≤d) :
    D*D^(d-1)=D^d := by
  rw [mul_comm,←pow_succ,Nat.sub_add_cancel pos]

private theorem scale_triangle_row_value (g a : R) (D : ℤ) (d : ℕ)
    (p : List ZP) (cap : p.length≤d+1) :
    horner ((D:R)*a) ((scaleTriangleRow d D p).map (fun f=>IntegerPolyRootReplay.eval f g))=
      (D:R)^d*horner a (p.map (fun f=>IntegerPolyRootReplay.eval f g)) := by
  induction p generalizing d with
  | nil=>simp [scaleTriangleRow,horner]
  | cons f p ih=>
    cases p with
    | nil=>
      change IntegerPolyRootReplay.eval (IntegerPolyRootReplay.scale (D^d) f) g+
        (D:R)*a*0=(D:R)^d*(IntegerPolyRootReplay.eval f g+a*0)
      simp only [IntegerPolyRootReplay.eval_scale,Int.cast_pow,mul_zero,add_zero]
    | cons q t=>
      have pos : 1≤d := by
        simp only [List.length_cons] at cap
        omega
      have subcap : (q::t).length≤(d-1)+1 := by
        simp only [List.length_cons] at cap ⊢
        omega
      change IntegerPolyRootReplay.eval (IntegerPolyRootReplay.scale (D^d) f) g+
          (D:R)*a*horner ((D:R)*a)
            ((scaleTriangleRow (d-1) D (q::t)).map (fun z=>IntegerPolyRootReplay.eval z g))=
        (D:R)^d*(IntegerPolyRootReplay.eval f g+
          a*horner a ((q::t).map (fun z=>IntegerPolyRootReplay.eval z g)))
      rw [IntegerPolyRootReplay.eval_scale,Int.cast_pow,ih (d-1) subcap]
      calc
        _=(D:R)^d*IntegerPolyRootReplay.eval f g+
            ((D:R)*(D:R)^(d-1))*(a*horner a ((q::t).map (fun z=>IntegerPolyRootReplay.eval z g))) := by ring
        _=_ := by rw [scale_triangle_power _ _ pos,mul_add]

/-- The actual triangle cap justifies the denominator-clearing scale;
it is valid for every scalar D, including zero. -/
theorem scale_triangle_value (g a b : R) (D : ℤ) (d : ℕ)
    (t : List (List ZP)) (cap : triangleDegree t≤d) :
    tensorValue g ((D:R)*a) ((D:R)*b) (scaleTriangle d D t)=
      (D:R)^d*tensorValue g a b t := by
  induction t generalizing d with
  | nil=>simp [scaleTriangle,tensorValue,horner]
  | cons p t ih=>
    cases t with
    | nil=>
      have rowcap : p.length≤d+1 := by
        change p.length-1≤d at cap
        omega
      change horner ((D:R)*a)
          ((scaleTriangleRow d D p).map (fun f=>IntegerPolyRootReplay.eval f g))+
          (D:R)*b*0=
        (D:R)^d*(horner a (p.map (fun f=>IntegerPolyRootReplay.eval f g))+b*0)
      rw [scale_triangle_row_value g a D d p rowcap]
      simp only [mul_zero,add_zero]
    | cons q t=>
      have bounds : p.length-1≤d ∧ 1+triangleDegree (q::t)≤d :=
        max_le_iff.mp (show max (p.length-1) (1+triangleDegree (q::t))≤d from cap)
      have pos : 1≤d := by omega
      have rowcap : p.length≤d+1 := by omega
      have subcap : triangleDegree (q::t)≤d-1 := by omega
      change horner ((D:R)*a)
          ((scaleTriangleRow d D p).map (fun f=>IntegerPolyRootReplay.eval f g))+
          (D:R)*b*tensorValue g ((D:R)*a) ((D:R)*b) (scaleTriangle (d-1) D (q::t))=
        (D:R)^d*(horner a (p.map (fun f=>IntegerPolyRootReplay.eval f g))+
          b*tensorValue g a b (q::t))
      rw [scale_triangle_row_value g a D d p rowcap,ih (d-1) subcap]
      calc
        _=(D:R)^d*horner a (p.map (fun f=>IntegerPolyRootReplay.eval f g))+
            ((D:R)*(D:R)^(d-1))*(b*tensorValue g a b (q::t)) := by ring
        _=_ := by rw [scale_triangle_power _ _ pos,mul_add]

private theorem coeff_integer_eval (p : ZP) (r : ℕ) :
    (IntegerPolyRootReplay.eval p (X:R[X])).coeff r=(p.getD r 0:R) := by
  induction p generalizing r with
  | nil=>rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih=>
    have ca : (a:R[X])=C (a:R) := (map_intCast (C : R→+*R[X]) a).symm
    cases r with
    | zero=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,
        add_zero,List.getD_cons_zero]
    | succ r=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,
        List.getD_cons_succ]
      exact ih r

private theorem coeff_constant_horner (a : R) (t : List R[X]) (r : ℕ) :
    (horner (C a) t).coeff r=horner a (t.map (fun f=>f.coeff r)) := by
  induction t with
  | nil=>simp [horner]
  | cons p t ih=>simp only [horner,coeff_add,coeff_C_mul,ih,List.map_cons]

/-- The diagonal coefficient commutes with the two scalar Horner
levels. This works over a polynomial coefficient ring as well. -/
theorem tensor_diagonal_coeff (r : ℕ) (a b : R) (t : List (List ZP)) :
    (tensorValue (X:R[X]) (C a) (C b) t).coeff r=tensorDiagonalRead r a b t := by
  unfold tensorValue tensorDiagonalRead
  rw [coeff_constant_horner]
  apply congrArg (horner b)
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p _
  rw [coeff_constant_horner]
  apply congrArg (horner a)
  simp only [List.map_map,Function.comp_def]
  exact List.map_congr_left (fun f _=>coeff_integer_eval f r)

theorem cap_reverse_getD (d r : ℕ) (p : ZP) (bound : r≤d) :
    (capReverse d p).getD r 0=p.getD (d-r) 0 := by
  induction d generalizing r p with
  | zero=>
    have eq : r=0 := Nat.eq_zero_of_le_zero bound
    subst r
    cases p <;> rfl
  | succ d ih=>
    by_cases small : r≤d
    · have len : r<(capReverse d p.tail).length := by
        rw [capReverse_length]
        omega
      rw [capReverse,List.getD_append _ _ _ _ len,ih r p.tail small]
      rw [show d+1-r=(d-r)+1 by omega]
      cases p <;> rfl
    · have eq : r=d+1 := by omega
      subst r
      have len : (capReverse d p.tail).length≤d+1 := (capReverse_length d p.tail).le
      rw [capReverse,List.getD_append_right _ _ _ _ len,capReverse_length,Nat.sub_self]
      cases p <;> rfl

private theorem scale_getD (D : ℤ) (p : ZP) (r : ℕ) :
    (IntegerPolyRootReplay.scale D p).getD r 0=D*p.getD r 0 := by
  simpa only [IntegerPolyRootReplay.scale,mul_zero] using
    (List.getD_map p (0:ℤ) (n:=r) (fun a=>D*a))

def scaledSliceRow (d : ℕ) (D : ℤ) (j : ℕ) : List ZP→ZP
  | []=>[]
  | p::q=>D^d*p.getD j 0::scaledSliceRow (d-1) D j q

def scaledSlice (d : ℕ) (D : ℤ) (j : ℕ) : List (List ZP)→List ZP
  | []=>[]
  | p::q=>scaledSliceRow d D j p::scaledSlice (d-1) D j q

private theorem scale_reverse_row_read (d k r : ℕ) (D : ℤ) (p : List ZP) (bound : r≤k) :
    (scaleTriangleRow d D (p.map (capReverse k))).map (fun f=>f.getD r 0)=
      scaledSliceRow d D (k-r) p := by
  induction p generalizing d with
  | nil=>rfl
  | cons f p ih=>
    simp only [List.map_cons,scaleTriangleRow,scale_getD,cap_reverse_getD k r f bound,
      scaledSliceRow,ih]

private theorem scale_reverse_tensor_read (d k r : ℕ) (D : ℤ) (t : List (List ZP))
    (bound : r≤k) :
    (scaleTriangle d D (reverseTensorCoeffs k t)).map (List.map (fun f=>f.getD r 0))=
      scaledSlice d D (k-r) t := by
  induction t generalizing d with
  | nil=>rfl
  | cons p t ih=>
    change (scaleTriangleRow d D (p.map (capReverse k))).map (fun f=>f.getD r 0)::
        (scaleTriangle (d-1) D (reverseTensorCoeffs k t)).map (List.map (fun f=>f.getD r 0))=
      scaledSliceRow d D (k-r) p::scaledSlice (d-1) D (k-r) t
    rw [scale_reverse_row_read d k r D p bound,ih]

def diagonalSliceValue (a b : R) (t : List ZP) : R :=
  horner b (t.map (fun p=>horner a (p.map (fun f : ℤ=>(f:R)))))

/-- Direct read from the original tensor at diagonal index k-r.
The scaled slice has just one integer per tensor cell. -/
theorem scale_reverse_tensor_diagonal_read (d k r : ℕ) (D : ℤ) (a b : R)
    (t : List (List ZP)) (bound : r≤k) :
    tensorDiagonalRead r a b (scaleTriangle d D (reverseTensorCoeffs k t))=
      diagonalSliceValue a b (scaledSlice d D (k-r) t) := by
  unfold tensorDiagonalRead diagonalSliceValue
  rw [←scale_reverse_tensor_read d k r D t bound]
  simp only [List.map_map,Function.comp_def]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
