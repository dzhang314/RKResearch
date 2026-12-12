module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ExprWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawQOrderTwo
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact raw gate and weighted triangular undo share the
signed cofactor windows. Their unused two larger cofactor tails
can be dropped: both expressions multiply those tails by X². -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model (gateOf)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (undo residualCofactors)

variable {m : ℕ} {R : Type*} [CommRing R]

def i38GateFromCofactors (r : Fin 4→I38Expr m) : I38Expr m :=
  r 0*r 3-r 1*r 2

theorem i38_gate_from_cofactors_read (env : Fin m→R) (r : Fin 4→I38Expr m) :
    i38ExprRead env (i38GateFromCofactors r)=gateOf (fun i=>i38ExprRead env (r i)) := by
  simp only [i38GateFromCofactors,gateOf,i38_read_mul,i38_read_sub]

def i38RearGuardExpr (v : I38Expr m) : I38Expr m :=
  v^3*(v-1)^2*(v-2)

def i38ReducedQExpr (g u v : I38Expr m) (r : Fin 4→I38Expr m) : Fin 4→I38Expr m :=
  let d:=i38RearGuardExpr u
  let e:=i38RearGuardExpr v
  let a:=g*(3-u)
  let b:=g*(3-v)
  let r₀:=r 0
  let r₁:=g*d*r 1
  let r₂:=g*e*r 2
  let r₃:=g^2*d*e*r 3
  ![r₀,r₁+a*r₀,r₂+b*r₀,r₃+b*r₁+a*r₂+a*b*r₀]

theorem i38_reduced_q_expr_read (env : Fin m→R) (g u v : I38Expr m) (r : Fin 4→I38Expr m)
    (i : Fin 4) :
    i38ExprRead env (i38ReducedQExpr g u v r i)=
      reducedCofactors (i38ExprRead env g) (i38ExprRead env u) (i38ExprRead env v)
        (fun j=>i38ExprRead env (r j)) i := by
  fin_cases i <;> simp [i38ReducedQExpr,i38RearGuardExpr,reducedCofactors,undo,residualCofactors,
    rearGuard,cut,i38_read_ofNat env 1,i38_read_ofNat env 2,i38_read_ofNat env 3]

private theorem dvd_two_times_three (a b : R[X]) (ha : (X:R[X])^2∣a) (hb : (X:R[X])^3∣b) :
    (X:R[X])^5∣a*b := by
  obtain ⟨a',ha⟩:=ha
  obtain ⟨b',hb⟩:=hb
  refine ⟨a'*b',?_⟩
  rw [ha,hb]
  ring

theorem i38_gate_larger_cofactor_tail (r s : Fin 4→R[X])
    (h₀ : r 0=s 0) (h₁ : r 1=s 1) (z₀ : (X:R[X])^2∣r 0) (z₁ : (X:R[X])^2∣r 1)
    (h₂ : (X:R[X])^3∣r 2-s 2) (h₃ : (X:R[X])^3∣r 3-s 3) :
    (X:R[X])^5∣gateOf r-gateOf s := by
  have e : gateOf r-gateOf s=r 0*(r 3-s 3)-r 1*(r 2-s 2) := by
    simp only [gateOf,h₀,h₁]
    ring
  rw [e]
  exact dvd_sub (dvd_two_times_three _ _ z₀ h₃) (dvd_two_times_three _ _ z₁ h₂)

theorem i38_reduced_q_larger_cofactor_tail (g u v : R[X]) (r s : Fin 4→R[X])
    (h₀ : r 0=s 0) (h₁ : r 1=s 1) (z : (X:R[X])^2∣rearGuard v)
    (h₂ : (X:R[X])^3∣r 2-s 2) (h₃ : (X:R[X])^3∣r 3-s 3) (i : Fin 4) :
    (X:R[X])^5∣reducedCofactors g u v r i-reducedCofactors g u v s i := by
  have z₂ := dvd_two_times_three (rearGuard v) (r 2-s 2) z h₂
  have z₃ := dvd_two_times_three (rearGuard v) (r 3-s 3) z h₃
  fin_cases i
  · simp [reducedCofactors,undo,residualCofactors,h₀]
  · simp [reducedCofactors,undo,residualCofactors,h₀,h₁]
  · change (X:R[X])^5∣reducedCofactors g u v r 2-reducedCofactors g u v s 2
    have e : reducedCofactors g u v r 2-reducedCofactors g u v s 2=
        g*(rearGuard v*(r 2-s 2)) := by
      simp [reducedCofactors,undo,residualCofactors,h₀] <;> ring
    rw [e]
    exact z₂.mul_left _
  · change (X:R[X])^5∣reducedCofactors g u v r 3-reducedCofactors g u v s 3
    have e : reducedCofactors g u v r 3-reducedCofactors g u v s 3=
        (g^2*rearGuard u)*(rearGuard v*(r 3-s 3))+
          (cut g u*g)*(rearGuard v*(r 2-s 2)) := by
      simp [reducedCofactors,undo,residualCofactors,h₀,h₁] <;> ring
    rw [e]
    exact dvd_add (z₃.mul_left _) (z₂.mul_left _)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
