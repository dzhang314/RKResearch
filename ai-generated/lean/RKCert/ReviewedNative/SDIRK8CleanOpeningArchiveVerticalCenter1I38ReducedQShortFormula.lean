module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38GateQExpr
import all RKCert.ReviewedNative.PolynomialFourColumnGuard
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exactly the short coefficient expressions of the triangular
undo. No moment, cofactor or model operation is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (shift_sq undo residualCofactors)
open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem i38_reduced_q0_projection (g u v : R) (r : Fin 4→R) :
    reducedCofactors g u v r 0=r 0 := rfl

theorem i38_reduced_q1_short_coeff (G V : R[X]) (u : R) (r : Fin 4→R[X])
    (z₀ : (X:R[X])^2∣r 0) (z₁ : (X:R[X])^2∣r 1) (j : ℕ) :
    (reducedCofactors G (C u) V r 1).coeff (j+2)=
      ∑ i∈Finset.range (j+1),G.coeff i*
        (rearGuard u*(r 1).coeff (j-i+2)+(3-u)*(r 0).coeff (j-i+2)) := by
  let r₀:=(r 0).divX.divX
  let r₁:=(r 1).divX.divX
  let T:=G*(C (rearGuard u)*r₁+C (3-u)*r₀)
  have U : rearGuard (C u)=C (rearGuard u) := by simp [rearGuard,map_ofNat]
  have J : cut G (C u)=G*C (3-u) := by simp [cut,map_ofNat]
  have h₀ : r 0=(X:R[X])^2*r₀ := shift_sq _ z₀
  have h₁ : r 1=(X:R[X])^2*r₁ := shift_sq _ z₁
  have e : reducedCofactors G (C u) V r 1=(X:R[X])^2*T := by
    change G*rearGuard (C u)*r 1+cut G (C u)*r 0=_
    rw [U,J,h₀,h₁]
    dsimp only [T]
    ring
  rw [e,coeff_X_pow_mul]
  change (G*(C (rearGuard u)*r₁+C (3-u)*r₀)).coeff j=_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => G.coeff i * (C (rearGuard u)*r₁+C (3-u)*r₀).coeff k) j]
  simp only [coeff_add,coeff_C_mul,r₀,r₁,coeff_divX]

theorem i38_rear_guard_affine (s : R) :
    let V:=C (1:R)+C s*X
    rearGuard V=(X:R[X])^2*(V^3*C (s^2)*(V-2)) := by
  let V:=C (1:R)+C s*X
  change rearGuard V=(X:R[X])^2*(V^3*C (s^2)*(V-2))
  have y : V-1=C s*X := by simp [V]
  have pc : (C s:R[X])^2=C (s^2) := (map_pow (C : R→+*R[X]) s 2).symm
  rw [rearGuard,y,mul_pow,pc]
  ring

theorem i38_reduced_q2_second_coeff (G : R[X]) (u s : R) (r : Fin 4→R[X])
    (z₀ : (X:R[X])^2∣r 0) :
    let V:=C (1:R)+C s*X
    (reducedCofactors G (C u) V r 2).coeff 2=
      G.coeff 0*(-s^2*(r 2).coeff 0+2*(r 0).coeff 2) := by
  let V:=C (1:R)+C s*X
  let r₀:=(r 0).divX.divX
  let B:=V^3*C (s^2)*(V-2)
  let T:=G*B*r 2+G*(3-V)*r₀
  have v : V.eval 0=1 := by simp [V]
  have d : rearGuard V=(X:R[X])^2*B := i38_rear_guard_affine s
  have r₀' : r 0=(X:R[X])^2*r₀ := shift_sq _ z₀
  have e : reducedCofactors G (C u) V r 2=(X:R[X])^2*T := by
    change G*rearGuard V*r 2+cut G V*r 0=_
    rw [d,r₀',cut]
    dsimp only [T]
    ring
  change (reducedCofactors G (C u) V r 2).coeff 2=_
  have hx : ((X:R[X])^2*T).coeff 2=T.coeff 0 := coeff_X_pow_mul T 2 0
  rw [e,hx,coeff_zero_eq_eval_zero]
  have b : B.eval 0= -s^2 := by
    simp only [B,eval_mul,eval_pow,eval_C,eval_sub,eval_ofNat,v] <;> ring
  simp only [T,eval_add,eval_mul,eval_sub,eval_ofNat,v,b,←coeff_zero_eq_eval_zero,r₀,coeff_divX] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
