module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb0Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb0Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb0Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb0Strip3
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb1Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb1Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb1Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb1Strip3
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb2Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb2Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb2Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb2Strip3
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb3Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb3Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb3Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearLimb3Strip3
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the four exact 29-entry outside-scale fits from
the already checked r2 strips. No new coefficient decisions. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

private theorem w0_r2_linear_strips_cover (P : Fin 29→Prop)
    (h0 : ∀ i : Fin 8,P ⟨i.val,by have hi:=i.isLt; omega⟩)
    (h1 : ∀ i : Fin 8,P ⟨8+i.val,by have hi:=i.isLt; omega⟩)
    (h2 : ∀ i : Fin 8,P ⟨16+i.val,by have hi:=i.isLt; omega⟩)
    (h3 : ∀ i : Fin 5,P ⟨24+i.val,by have hi:=i.isLt; omega⟩)
    (i : Fin 29) : P i := by
  have hi := i.isLt
  by_cases b0 : i.val<8
  · let j : Fin 8:=⟨i.val,b0⟩
    have e : (⟨j.val,by have hj:=j.isLt; omega⟩ : Fin 29)=i := Fin.ext rfl
    simpa only [e] using h0 j
  by_cases b1 : i.val<16
  · let j : Fin 8:=⟨i.val-8,by omega⟩
    have e : (⟨8+j.val,by have hj:=j.isLt; omega⟩ : Fin 29)=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [e] using h1 j
  by_cases b2 : i.val<24
  · let j : Fin 8:=⟨i.val-16,by omega⟩
    have e : (⟨16+j.val,by have hj:=j.isLt; omega⟩ : Fin 29)=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [e] using h2 j
  let j : Fin 5:=⟨i.val-24,by omega⟩
  have e : (⟨24+j.val,by have hj:=j.isLt; omega⟩ : Fin 29)=i := by
    apply Fin.ext
    dsimp only [j]
    omega
  simpa only [e] using h3 j

theorem quadratic_w0_r2_linear_fit_checked :
    QuadraticW0R2LinearFit quadraticW0R2BareCheckedTape := by
  refine quadratic_w0_r2_linear_fit_of_slots quadraticW0R2BareCheckedTape
    quadratic_w0_r2_bare_checked_length ?_
  intro k
  fin_cases k
  · exact w0_r2_linear_strips_cover
      (fun i=>QuadraticW0R2LinearSlotFit quadraticW0R2BareCheckedTape 0 i)
      quadratic_w0_r2_linear_limb0_strip0 quadratic_w0_r2_linear_limb0_strip1
      quadratic_w0_r2_linear_limb0_strip2 quadratic_w0_r2_linear_limb0_strip3
  · exact w0_r2_linear_strips_cover
      (fun i=>QuadraticW0R2LinearSlotFit quadraticW0R2BareCheckedTape 1 i)
      quadratic_w0_r2_linear_limb1_strip0 quadratic_w0_r2_linear_limb1_strip1
      quadratic_w0_r2_linear_limb1_strip2 quadratic_w0_r2_linear_limb1_strip3
  · exact w0_r2_linear_strips_cover
      (fun i=>QuadraticW0R2LinearSlotFit quadraticW0R2BareCheckedTape 2 i)
      quadratic_w0_r2_linear_limb2_strip0 quadratic_w0_r2_linear_limb2_strip1
      quadratic_w0_r2_linear_limb2_strip2 quadratic_w0_r2_linear_limb2_strip3
  · exact w0_r2_linear_strips_cover
      (fun i=>QuadraticW0R2LinearSlotFit quadraticW0R2BareCheckedTape 3 i)
      quadratic_w0_r2_linear_limb3_strip0 quadratic_w0_r2_linear_limb3_strip1
      quadratic_w0_r2_linear_limb3_strip2 quadratic_w0_r2_linear_limb3_strip3

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
