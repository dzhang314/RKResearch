module
public import SDIRKSevenArithmeticProfile
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Matrix
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*}

/-- Put three specified columns into a literal three-by-three matrix. -/
def threeColumns (a b c : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j => (![a,b,c] : Fin 3 → (Fin 3 → K)) j i

@[simp] lemma threeColumns_zero (a b c : Fin 3 → K) (i : Fin 3) :
    threeColumns a b c i 0 = a i := rfl
@[simp] lemma threeColumns_one (a b c : Fin 3 → K) (i : Fin 3) :
    threeColumns a b c i 1 = b i := rfl
@[simp] lemma threeColumns_two (a b c : Fin 3 → K) (i : Fin 3) :
    threeColumns a b c i 2 = c i := rfl

variable [Field K]

lemma det_threeColumns (a b c : Fin 3 → K) : (threeColumns a b c).det=det3Vec a b c := by
  rw [Matrix.det_fin_three]
  simp only [threeColumns_zero, threeColumns_one, threeColumns_two, det3Vec]
  ring

lemma det_threeColumns_scale (a b c : Fin 3 → K) (p q r : K) :
    (threeColumns (p • a) (q • b) (r • c)).det = p*q*r*(threeColumns a b c).det := by
  simp only [det_threeColumns, det3Vec, Pi.smul_apply, smul_eq_mul]
  ring

lemma det3Vec_swap (p q a : Fin 3 → K) : det3Vec q p a = -(det3Vec p q a) := by
  unfold det3Vec
  ring

/-- The common determinant factor for one physical bank. It is computed
and multiplied, not canceled, in the actual projection. -/
def weightFactor (x p : Fin 3 → K) (α β : K) : K :=
  (α^3*β)*(∏ i, quadraticEval x p i)*(Matrix.vandermonde x).det

/-- Denominator-cleared comparison of a sampled determinant with its
coefficient determinant. This does not use invertibility of either
Vandermonde or any selected profile direction. -/
lemma rawDet_factor (x p q a L : Fin 3 → K) (α β : K)
    (hL : ∀ i, quadraticEval x p i * quadraticEval x a i = L i) :
    (threeColumns (fun i => (α*quadraticEval x p i)^2)
      (fun i => (α*quadraticEval x p i)*(β*quadraticEval x q i)) L).det =
      weightFactor x p α β * det3Vec p q a := by
  let w := quadraticEval x p
  let c₀ : Fin 3 → K := fun i => w i*quadraticEval x p i
  let c₁ : Fin 3 → K := fun i => w i*quadraticEval x q i
  have h₀ : (fun i => (α*quadraticEval x p i)^2) = α^2 • c₀ := by
    funext i; simp only [c₀,w,Pi.smul_apply,smul_eq_mul]; ring
  have h₁ : (fun i => (α*quadraticEval x p i)*(β*quadraticEval x q i)) = (α*β) • c₁ := by
    funext i; simp only [c₁,w,Pi.smul_apply,smul_eq_mul]; ring
  have hm : threeColumns c₀ c₁ L = Matrix.diagonal w * (Matrix.vandermonde x * threeColumns p q a) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have cover : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases cover j with rfl | rfl | rfl
    · simp only [c₀, threeColumns_zero, Matrix.vandermonde_apply, quadraticEval_apply]
    · simp only [c₁, threeColumns_one, Matrix.vandermonde_apply, quadraticEval_apply]
    · rw [threeColumns_two, ← hL i]
      simp only [w, threeColumns_two, Matrix.vandermonde_apply, quadraticEval_apply]
  rw [h₀,h₁]
  calc
    _ = α^2*(α*β)*(threeColumns c₀ c₁ L).det := by
      simpa only [one_smul, mul_one] using det_threeColumns_scale c₀ c₁ L (α^2) (α*β) 1
    _ = _ := by
      rw [hm, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul, det_threeColumns]
      simp only [w,weightFactor]
      ring

/-- `j=0` is Legendre 3 and `j=1` is Legendre 4; the clock is normalized to
an interval of algebraic length `z`. -/
def legScalar (j : Fin 2) (z X : K) : K :=
  if j = 0 then 20*X^3-30*z*X^2+12*z^2*X-z^3
  else 70*X^4-140*z*X^3+90*z^2*X^2-20*z^3*X+z^4

def legSign (j : Fin 2) : K := if j=0 then -1 else 1

lemma legScalar_reflect (j : Fin 2) (z x : K) : legScalar j z (z-x)=legSign j*legScalar j z x := by
  fin_cases j <;> simp [legScalar,legSign] <;> ring

abbrev legSlot (j : Fin 2) : Fin 3 := j.castLE (by decide)

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {z : K}

private lemma trace_product (p : Fin 3 → Fin 8)
    (hx : Function.Injective (bankClock z A p)) (hg : ∀ i, seed z A (p i) ≠ 0)
    (f : Fin 8 → K) (i : Fin 3) :
    quadraticEval (bankClock z A p) (trace z A p hx (seedSquare z A)) i *
      quadraticEval (bankClock z A p) (trace z A p hx f) i = f (p i) := by
  rw [evaluate_trace_square p hx hg, evaluate_trace, dividedRead_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (hg i), one_mul]

private lemma trace_product_scale (p : Fin 3 → Fin 8)
    (hx : Function.Injective (bankClock z A p)) (hg : ∀ i, seed z A (p i) ≠ 0)
    (f : Fin 8 → K) (i : Fin 3) (s : K) (hs : s≠0) :
    quadraticEval (bankClock z A p) (s⁻¹ • trace z A p hx (seedSquare z A)) i *
      quadraticEval (bankClock z A p) (s • trace z A p hx f) i = f (p i) := by
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    _ = (s⁻¹*s)*(quadraticEval (bankClock z A p) (trace z A p hx (seedSquare z A)) i *
        quadraticEval (bankClock z A p) (trace z A p hx f) i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs, one_mul, trace_product p hx hg]

lemma front_legendre_product (bank : LiteralBanks z A) (j : Fin 2) (i : Fin 3) :
    quadraticEval (bankClock z A frontStage) (frontProfiles bank 2) i *
      quadraticEval (bankClock z A frontStage) (frontProfiles bank (legSlot j)) i =
        legScalar j z (bankClock z A frontStage i) := by
  fin_cases j
  · exact trace_product frontStage bank.frontDistinct bank.frontNonzero (leg3 z A) i
  · exact trace_product frontStage bank.frontDistinct bank.frontNonzero (leg4 z A) i

lemma rear_legendre_product (bank : LiteralBanks z A) (j : Fin 2) (i : Fin 3) :
    quadraticEval (bankClock z A rearStage) (rearProfiles bank 2) i *
      quadraticEval (bankClock z A rearStage) (rearProfiles bank (legSlot j)) i =
        legScalar j z (bankClock z A rearStage i) := by
  fin_cases j
  · exact trace_product_scale rearStage bank.rearDistinct bank.rearNonzero (leg3 z A) i
      (endScale z A) (bank.rearNonzero 0)
  · exact trace_product_scale rearStage bank.rearDistinct bank.rearNonzero (leg4 z A) i
      (endScale z A) (bank.rearNonzero 0)

/-- The three ordinary A-phase labels in their own origin variable. -/
def localClock (s : K) (i : Fin 3) : K := 1+(i.val:K)*s

/-- The undoubled `D₃` or `D₄` from the written scalar projection. -/
def scalarD (j : Fin 2) (z u v : K) : K :=
  (threeColumns (fun i => (arithmeticH u (localClock u i))^2)
    (fun i => arithmeticH u (localClock u i)*arithmeticH v (z-localClock u i))
    (fun i => legScalar j z (localClock u i))).det

/-- The integer-profile normalization used by `check-complete.py`: use
`2 H` in both of the first two determinant columns. -/
def certificateD (j : Fin 2) (z u v : K) : K :=
  (threeColumns (fun i => (2*arithmeticH u (localClock u i))^2)
    (fun i => (2*arithmeticH u (localClock u i))*(2*arithmeticH v (z-localClock u i)))
    (fun i => legScalar j z (localClock u i))).det

lemma certificateD_eq (j : Fin 2) (z u v : K) : certificateD j z u v = 16*scalarD j z u v := by
  unfold certificateD scalarD
  have e₀ : (fun i : Fin 3 => (2*arithmeticH u (localClock u i))^2) =
      (4:K) • (fun i : Fin 3 => (arithmeticH u (localClock u i))^2) := by
    funext i; simp only [Pi.smul_apply,smul_eq_mul]; ring
  have e₁ : (fun i : Fin 3 => (2*arithmeticH u (localClock u i))*(2*arithmeticH v (z-localClock u i))) =
      (4:K) • (fun i : Fin 3 => arithmeticH u (localClock u i)*arithmeticH v (z-localClock u i)) := by
    funext i; simp only [Pi.smul_apply,smul_eq_mul]; ring
  rw [e₀,e₁]
  simpa only [one_smul, mul_one, show (4:K)*4=16 by norm_num] using
    det_threeColumns_scale _ _ (fun i => legScalar j z (localClock u i)) (4:K) 4 1

variable [CharZero K]

private lemma eval_front_H {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) (x : Fin 3 → K) (i : Fin 3) :
    arithmeticH u (x i)=arithmeticH u 1 * quadraticEval x (frontProfiles bank 2) i := by
  rw [frontProfile_arithmetic bank face]
  have e := (eq_div_iff (face.frontRead.normalizer_ne_zero face.u_ne)).mp (eval_arithFront u x i)
  exact e.symm.trans (mul_comm _ _)

private lemma eval_rear_H {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) (x : Fin 3 → K) (i : Fin 3) :
    arithmeticH v (z-x i)=arithmeticH v 1 * quadraticEval x (rearProfiles bank 2) i := by
  rw [rearProfile_arithmetic bank face]
  have e := (eq_div_iff (face.rearRead.normalizer_ne_zero face.v_ne)).mp (eval_arithRear z v x i)
  exact e.symm.trans (mul_comm _ _)

/-- The front raw scalar determinant is a common factor times the
corresponding normalized coefficient determinant. -/
theorem scalarD_front_factor {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) (j : Fin 2) :
    scalarD j z u v =
      weightFactor (bankClock z A frontStage) (frontProfiles bank 2)
        (arithmeticH u 1) (arithmeticH v 1) *
      det3Vec (frontProfiles bank 2) (rearProfiles bank 2) (frontProfiles bank (legSlot j)) := by
  let x := bankClock z A frontStage
  let p := frontProfiles bank 2
  let q := rearProfiles bank 2
  have hx (i : Fin 3) : x i=localClock u i := face.frontClock i
  have a : (fun i => (arithmeticH u (localClock u i))^2) =
      (fun i => (arithmeticH u 1*quadraticEval x p i)^2) := by
    funext i; rw [← hx i, eval_front_H bank face x i]
  have c : (fun i => arithmeticH u (localClock u i)*arithmeticH v (z-localClock u i)) =
      (fun i => (arithmeticH u 1*quadraticEval x p i)*(arithmeticH v 1*quadraticEval x q i)) := by
    funext i; rw [← hx i, eval_front_H bank face x i, eval_rear_H bank face x i]
  have L : (fun i => legScalar j z (localClock u i)) = (fun i => legScalar j z (x i)) := by
    funext i; rw [hx]
  unfold scalarD
  rw [a,c,L]
  exact rawDet_factor x p q _ _ _ _ (front_legendre_product bank j)

/-- At the rear, reflection contributes the Legendre parity and the two
seed columns swap. This statement clears both factors without canceling
one of the projected read directions. -/
theorem scalarD_rear_factor {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) (j : Fin 2) :
    scalarD j z v u =
      -(legSign j) * weightFactor (bankClock z A rearStage) (rearProfiles bank 2)
        (arithmeticH v 1) (arithmeticH u 1) *
      det3Vec (frontProfiles bank 2) (rearProfiles bank 2) (rearProfiles bank (legSlot j)) := by
  let x := bankClock z A rearStage
  let p := frontProfiles bank 2
  let q := rearProfiles bank 2
  have hx (i : Fin 3) : z-x i=localClock v i := by
    change z-clock z A (rearStage i)=_
    rw [face.rearClock]
    unfold localClock
    ring
  have hx' (i : Fin 3) : z-localClock v i=x i := by rw [←hx i, sub_sub_cancel]
  have a : (fun i => (arithmeticH v (localClock v i))^2) =
      (fun i => (arithmeticH v 1*quadraticEval x q i)^2) := by
    funext i; rw [← hx i, eval_rear_H bank face x i]
  have c : (fun i => arithmeticH v (localClock v i)*arithmeticH u (z-localClock v i)) =
      (fun i => (arithmeticH v 1*quadraticEval x q i)*(arithmeticH u 1*quadraticEval x p i)) := by
    funext i; rw [hx' i, ← hx i, eval_rear_H bank face x i, eval_front_H bank face x i]
  let L : Fin 3 → K := fun i => legScalar j z (x i)
  have hL : (fun i => legScalar j z (localClock v i)) = (legSign j : K) • L := by
    funext i
    change legScalar j z (localClock v i)=legSign j*legScalar j z (x i)
    rw [←hx i, legScalar_reflect]
  unfold scalarD
  rw [a,c,hL]
  calc
    _ = legSign j * (threeColumns (fun i => (arithmeticH v 1*quadraticEval x q i)^2)
        (fun i => (arithmeticH v 1*quadraticEval x q i)*(arithmeticH u 1*quadraticEval x p i)) L).det := by
      simpa only [one_smul, one_mul] using det_threeColumns_scale _ _ L (1:K) 1 (legSign j)
    _ = _ := by
      rw [rawDet_factor x q p _ L _ _ (rear_legendre_product bank j), det3Vec_swap]
      ring

/-- Exact physical ingress to the scalar `D₃D₄+D₄D₃` equation. The inputs
are the literal reviewed order, the bank guards, and the precise local
A-phase clock and seed equations, not a rank or nonalignment premise. -/
theorem actual_scalar_projection_zero (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i, A i i≠0) (hb : ∀ i, b i≠0) {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) :
    scalarD 0 z u v * scalarD 1 z v u + scalarD 1 z u v * scalarD 0 z v u = 0 := by
  let p := frontProfiles bank 2; let q := rearProfiles bank 2
  let ff := weightFactor (bankClock z A frontStage) p (arithmeticH u 1) (arithmeticH v 1)
  let rr := weightFactor (bankClock z A rearStage) q (arithmeticH v 1) (arithmeticH u 1)
  let f := fun j : Fin 3 => det3Vec p q (frontProfiles bank j)
  let g := fun j : Fin 3 => det3Vec p q (rearProfiles bank j)
  have f₀ : scalarD 0 z u v=ff*f 0 := scalarD_front_factor bank face 0
  have f₁ : scalarD 1 z u v=ff*f 1 := scalarD_front_factor bank face 1
  have j₀ : legSlot (0:Fin 2)=(0:Fin 3) := by decide
  have j₁ : legSlot (1:Fin 2)=(1:Fin 3) := by decide
  have s₀ : (legSign (0:Fin 2):K)=-1 := rfl
  have s₁ : (legSign (1:Fin 2):K)=1 := rfl
  have r₀ : scalarD 0 z v u=rr*g 0 := by
    simpa only [j₀,s₀,neg_neg,one_mul,rr,g,p,q] using scalarD_rear_factor bank face 0
  have r₁ : scalarD 1 z v u=-rr*g 1 := by
    simpa only [j₁,s₁,neg_mul,one_mul,rr,g,p,q] using scalarD_rear_factor bank face 1
  have h : g 0*f 1-g 1*f 0=0 := actual_pencil_projection_zero ho ha hn hb bank
  rw [f₀,f₁,r₀,r₁]
  calc
    _ = ff*rr*(g 0*f 1-g 1*f 0) := by ring
    _ = 0 := by rw [h,mul_zero]

/-- The same equation, literally with the doubled `H` normalization in the
complete arithmetic certificate. Only the separately guarded polynomial
content division from that certificate remains to be attached. -/
theorem actual_certificate_projection_zero (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i, A i i≠0) (hb : ∀ i, b i≠0) {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) :
    certificateD 0 z u v * certificateD 1 z v u + certificateD 1 z u v * certificateD 0 z v u = 0 := by
  simp only [certificateD_eq]
  calc
    _ = (256:K)*(scalarD 0 z u v*scalarD 1 z v u+scalarD 1 z u v*scalarD 0 z v u) := by ring
    _ = 0 := by rw [actual_scalar_projection_zero ho ha hn hb bank face, mul_zero]

#print axioms rawDet_factor
#print axioms actual_scalar_projection_zero
#print axioms actual_certificate_projection_zero

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
