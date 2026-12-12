module

public import RKCert.ReviewedNative.ValuationBivariateFirstRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1GateEulerSlope
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The original two small cofactors vanish to second order on
every formal path with exact clean cubic center and tangent
direction proportional to (a²,1). Higher coefficients are free. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalHistorical (centerOneCofactorDiagPoly centerOneCofactorRearPoly
  center_one_raw_R01_euler_tangent_zero)
open VerticalCenter1Sparse (exact_clean_center_one_raw_R01_zero_on_cubic)

variable {R : Type*} [CommRing R]

private noncomputable def oneCofactorBi (u : R) (i : Fin 4) : BiPoly R :=
  archiveRawNormalizedR (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem one_cofactor_bi_curve (u : R) (g v : R[X]) (i : Fin 4) :
    (oneCofactorBi u i).eval₂ (compRingHom g) v=archiveRawNormalizedR g (C u) v i := by
  simpa only [oneCofactorBi,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_compRingHom_apply,
    X_comp,C_comp] using archive_raw_normalized_R_map (eval₂RingHom (compRingHom g) v)
      (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem one_cofactor_bi_diag (u : R) (i : Fin 4) :
    (oneCofactorBi u i).eval (C (1:R))=centerOneCofactorDiagPoly u i := by
  simpa only [oneCofactorBi,centerOneCofactorDiagPoly,coe_evalRingHom,eval_X,eval_C,map_one]
    using archive_raw_normalized_R_map (evalRingHom (C (1:R)))
      (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem one_cofactor_bi_rear (u a : R) (i : Fin 4) :
    (oneCofactorBi u i).map (evalRingHom a)=centerOneCofactorRearPoly a u i := by
  simpa only [oneCofactorBi,centerOneCofactorRearPoly,coe_mapRingHom,map_C,map_X,
    coe_evalRingHom,eval_X,eval_C] using
    archive_raw_normalized_R_map (mapRingHom (evalRingHom a))
      (C (X:R[X])) (C (C u)) (X:(R[X])[X]) i

private theorem one_cofactor_centered_first (u a : R) (i : Fin 4) :
    let E:=centered (oneCofactorBi u i) a (1:R)
    mixedCoeff E 0 0=archiveRawNormalizedR a u (1:R) i ∧
    mixedCoeff E 1 0=(centerOneCofactorDiagPoly u i).derivative.eval a ∧
    mixedCoeff E 0 1=(centerOneCofactorRearPoly a u i).derivative.eval 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_zero',one_cofactor_bi_diag,
      center_one_cofactor_diag_eval]
  · rw [centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_one',one_cofactor_bi_diag]
  · rw [centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_one']
    have e:=eval_map_apply (p:=(oneCofactorBi u i).derivative) (f:=evalRingHom a) (C (1:R))
    rw [←derivative_map,one_cofactor_bi_rear,coe_evalRingHom,eval_C] at e
    exact e.symm

theorem center_one_cofactor_first_path_read (u a : R) (G V : R[X])
    (g₀ : G.coeff 0=a) (v₀ : V.coeff 0=1) (i : Fin 4) :
    let r:=archiveRawNormalizedR G (C u) V i
    r.coeff 0=archiveRawNormalizedR a u (1:R) i ∧
    r.coeff 1=G.coeff 1*(centerOneCofactorDiagPoly u i).derivative.eval a+
      V.coeff 1*(centerOneCofactorRearPoly a u i).derivative.eval 1 := by
  let E:=centered (oneCofactorBi u i) a (1:R)
  let x:=G-C a
  let y:=V-C (1:R)
  have hx : x.coeff 0=0 := by simp only [x,coeff_sub,coeff_C_zero,g₀,sub_self]
  have hy : y.coeff 0=0 := by simp only [y,coeff_sub,coeff_C_zero,v₀,sub_self]
  have xx : x+C a=G := sub_add_cancel _ _
  have yy : y+C (1:R)=V := sub_add_cancel _ _
  have x₁ : x.coeff 1=G.coeff 1 := by simp only [x,coeff_sub,coeff_C_succ,sub_zero]
  have y₁ : y.coeff 1=V.coeff 1 := by simp only [y,coeff_sub,coeff_C_succ,sub_zero]
  have s : E.eval₂ (compRingHom x) y=archiveRawNormalizedR G (C u) V i := by
    dsimp only [E]
    rw [centered_bivariate_curve,xx,yy,one_cofactor_bi_curve]
  obtain ⟨u₀,u₁,u₂⟩:=one_cofactor_centered_first u a i
  have e:=bivariate_curve_initial E x y hx hy
  change (E.eval₂ (compRingHom x) y).coeff 0=mixedCoeff E 0 0 ∧
    (E.eval₂ (compRingHom x) y).coeff 1=x.coeff 1*mixedCoeff E 1 0+
      y.coeff 1*mixedCoeff E 0 1 at e
  change mixedCoeff E 0 0=_ at u₀
  change mixedCoeff E 1 0=_ at u₁
  change mixedCoeff E 0 1=_ at u₂
  rw [s,x₁,y₁,u₀,u₁,u₂] at e
  exact e

theorem center_one_cofactor_first_path_Xsq [IsDomain R] [CharZero R] (u a : R) (G V : R[X])
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (g₀ : G.coeff 0=a) (v₀ : V.coeff 0=1) (tangent : G.coeff 1=a^2*V.coeff 1) :
    (X:R[X])^2∣archiveRawNormalizedR G (C u) V 0 ∧
    (X:R[X])^2∣archiveRawNormalizedR G (C u) V 1 := by
  obtain ⟨z₀,z₁⟩:=exact_clean_center_one_raw_R01_zero_on_cubic a u clean root
  obtain ⟨t₀,t₁⟩:=center_one_raw_R01_euler_tangent_zero a u clean root
  have r₀:=center_one_cofactor_first_path_read u a G V g₀ v₀ 0
  have r₁:=center_one_cofactor_first_path_read u a G V g₀ v₀ 1
  constructor
  · apply X_pow_dvd_iff.mpr
    intro k hk
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact r₀.1.trans z₀
    · rw [r₀.2,tangent]
      linear_combination V.coeff 1*t₀
  · apply X_pow_dvd_iff.mpr
    intro k hk
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact r₁.1.trans z₁
    · rw [r₁.2,tangent]
      linear_combination V.coeff 1*t₁

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
