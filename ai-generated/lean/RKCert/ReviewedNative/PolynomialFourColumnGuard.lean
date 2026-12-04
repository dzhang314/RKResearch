module

public import RKCert.ReviewedNative.PolynomialRankOneConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A unit-triangular shift of the four bilinear columns preserves
common cofactor factors. Proportional constant columns pay two
additional powers of the diagonal variable. -/
namespace RKResearch.Certified.PolynomialFourColumnGuard
open RKResearch.Certified.SmallProjectiveCubicCut
open PolynomialRankOneConstantColumns Polynomial

variable {R : Type*} [CommRing R]

def cofactors (c : Fin 4→Segre.Col R) : Fin 4→R :=
  ![Segre.det (c 1) (c 2) (c 3),-Segre.det (c 0) (c 2) (c 3),
    Segre.det (c 0) (c 1) (c 3),-Segre.det (c 0) (c 1) (c 2)]

def shift (u v : R) (c : Fin 4→Segre.Col R) : Fin 4→Segre.Col R :=
  ![add (add (add (c 0) (scale u (c 1))) (scale v (c 2))) (scale (u*v) (c 3)),
    add (c 1) (scale v (c 3)),add (c 2) (scale u (c 3)),c 3]

def undo (u v : R) (q : Fin 4→R) : Fin 4→R :=
  ![q 0,q 1+u*q 0,q 2+v*q 0,q 3+v*q 1+u*q 2+u*v*q 0]

theorem cofactors_shift (u v : R) (c : Fin 4→Segre.Col R) :
    cofactors c=undo u v (cofactors (shift u v c)) := by
  funext i
  fin_cases i <;> simp [cofactors,undo,shift,Segre.det,add,scale] <;> ring

def guardColumns (g du dv : R) (z : Fin 4→Segre.Col R) : Fin 4→Segre.Col R :=
  ![scale (g^2*du*dv) (z 0),scale (g*dv) (z 1),scale (g*du) (z 2),z 3]

def guardCofactors (g du dv : R) (q : Fin 4→R) : Fin 4→R :=
  ![g^2*du*dv*q 0,g^3*du^2*dv*q 1,g^3*du*dv^2*q 2,g^4*du^2*dv^2*q 3]

theorem cofactors_guard_columns (g du dv : R) (z : Fin 4→Segre.Col R) :
    cofactors (guardColumns g du dv z)=guardCofactors g du dv (cofactors z) := by
  funext i
  fin_cases i <;> simp [cofactors,guardColumns,guardCofactors,Segre.det,scale] <;> ring

theorem cofactors_constant_sq (z : Fin 4→Segre.Col R[X]) (s : Fin 4→R)
    (line : Segre.Col R) (h : ∀i,constant (z i)=scale (s i) line) :
    ∀i,(X:R[X])^2∣cofactors z i := by
  intro i
  fin_cases i
  · change (X:R[X])^2∣Segre.det (z 1) (z 2) (z 3)
    exact det_X_sq_of_common_constant _ _ _ line _ _ _ (h 1) (h 2) (h 3)
  · change (X:R[X])^2∣-Segre.det (z 0) (z 2) (z 3)
    exact dvd_neg.mpr (det_X_sq_of_common_constant _ _ _ line _ _ _ (h 0) (h 2) (h 3))
  · change (X:R[X])^2∣Segre.det (z 0) (z 1) (z 3)
    exact det_X_sq_of_common_constant _ _ _ line _ _ _ (h 0) (h 1) (h 3)
  · change (X:R[X])^2∣-Segre.det (z 0) (z 1) (z 2)
    exact dvd_neg.mpr (det_X_sq_of_common_constant _ _ _ line _ _ _ (h 0) (h 1) (h 2))

private theorem divX_mul (p : R[X]) : (X*p).divX=p := by
  ext n
  simp [Polynomial.coeff_divX,coeff_X_mul]

private theorem shift_sq (p : R[X]) (h : (X:R[X])^2∣p) : p=X^2*p.divX.divX := by
  obtain ⟨q,rfl⟩:=h
  rw [pow_two,mul_assoc,divX_mul,divX_mul]
  exact (mul_assoc (X:R[X]) X q).symm

noncomputable def shiftedWitness (z : Fin 4→Segre.Col R[X]) (i : Fin 4) : R[X] :=
  (cofactors z i).divX.divX

def residualCofactors (g du dv : R) (q : Fin 4→R) : Fin 4→R :=
  ![q 0,g*du*q 1,g*dv*q 2,g^2*du*dv*q 3]

/-- The witness is obtained by two coefficient shifts, never by
inverting an evaluated variable, ratio, or column entry. -/
theorem four_cofactor_factor (c z : Fin 4→Segre.Col R[X]) (u v du dv : R[X])
    (s : Fin 4→R) (line : Segre.Col R)
    (column : shift u v c=guardColumns X du dv z)
    (const : ∀i,constant (z i)=scale (s i) line) :
    ∀i,cofactors c i=(X^4*du*dv)*
      undo u v (residualCofactors X du dv (shiftedWitness z)) i := by
  have h (i : Fin 4) : cofactors z i=X^2*shiftedWitness z i :=
    shift_sq (cofactors z i) (cofactors_constant_sq z s line const i)
  intro i
  rw [cofactors_shift u v c,column,cofactors_guard_columns]
  fin_cases i <;> simp [undo,guardCofactors,residualCofactors,h] <;> ring

end RKResearch.Certified.PolynomialFourColumnGuard
