module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb0Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb0Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb0Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb0Strip3
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb1Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb1Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb1Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb1Strip3
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb2Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb2Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb2Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb2Strip3
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb3Strip0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb3Strip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb3Strip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearLimb3Strip3
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the four exact 33-entry fits and recover only the
original W0 residual r0 modulo X^33. No coefficients are evaluated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

private theorem w0_r0_linear_strips_cover (P : Fin 30→Prop)
    (h0 : ∀ i : Fin 8,P ⟨i.val,by have hi:=i.isLt; omega⟩)
    (h1 : ∀ i : Fin 8,P ⟨8+i.val,by have hi:=i.isLt; omega⟩)
    (h2 : ∀ i : Fin 8,P ⟨16+i.val,by have hi:=i.isLt; omega⟩)
    (h3 : ∀ i : Fin 6,P ⟨24+i.val,by have hi:=i.isLt; omega⟩)
    (i : Fin 30) : P i := by
  have hi := i.isLt
  by_cases b0 : i.val<8
  · let j : Fin 8:=⟨i.val,b0⟩
    have e : (⟨j.val,by have hj:=j.isLt; omega⟩ : Fin 30)=i := Fin.ext rfl
    simpa only [e] using h0 j
  by_cases b1 : i.val<16
  · let j : Fin 8:=⟨i.val-8,by omega⟩
    have e : (⟨8+j.val,by have hj:=j.isLt; omega⟩ : Fin 30)=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [e] using h1 j
  by_cases b2 : i.val<24
  · let j : Fin 8:=⟨i.val-16,by omega⟩
    have e : (⟨16+j.val,by have hj:=j.isLt; omega⟩ : Fin 30)=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [e] using h2 j
  let j : Fin 6:=⟨i.val-24,by omega⟩
  have e : (⟨24+j.val,by have hj:=j.isLt; omega⟩ : Fin 30)=i := by
    apply Fin.ext
    dsimp only [j]
    omega
  simpa only [e] using h3 j

theorem quadratic_w0_r0_linear_fit_checked :
    QuadraticW0R0LinearFit quadraticW0R0DotCheckedTape := by
  refine quadratic_w0_r0_linear_fit_of_slots quadraticW0R0DotCheckedTape
    quadratic_w0_r0_dot_length quadratic_w0_r0_dot_prefix ?_
  intro k
  fin_cases k
  · exact w0_r0_linear_strips_cover
      (fun i=>QuadraticW0R0TailSlotFit quadraticW0R0DotCheckedTape 0 i)
      quadratic_w0_r0_linear_limb0_strip0 quadratic_w0_r0_linear_limb0_strip1
      quadratic_w0_r0_linear_limb0_strip2 quadratic_w0_r0_linear_limb0_strip3
  · exact w0_r0_linear_strips_cover
      (fun i=>QuadraticW0R0TailSlotFit quadraticW0R0DotCheckedTape 1 i)
      quadratic_w0_r0_linear_limb1_strip0 quadratic_w0_r0_linear_limb1_strip1
      quadratic_w0_r0_linear_limb1_strip2 quadratic_w0_r0_linear_limb1_strip3
  · exact w0_r0_linear_strips_cover
      (fun i=>QuadraticW0R0TailSlotFit quadraticW0R0DotCheckedTape 2 i)
      quadratic_w0_r0_linear_limb2_strip0 quadratic_w0_r0_linear_limb2_strip1
      quadratic_w0_r0_linear_limb2_strip2 quadratic_w0_r0_linear_limb2_strip3
  · exact w0_r0_linear_strips_cover
      (fun i=>QuadraticW0R0TailSlotFit quadraticW0R0DotCheckedTape 3 i)
      quadratic_w0_r0_linear_limb3_strip0 quadratic_w0_r0_linear_limb3_strip1
      quadratic_w0_r0_linear_limb3_strip2 quadratic_w0_r0_linear_limb3_strip3

theorem actual_quadratic_W0_r0_fit_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 0
    (X:K[X])^33∣quadraticNormalizedResidual X u v 0-X^3*q :=
  actual_quadratic_W0_r0_fit_from_linear a b ha hb quadratic_w0_r0_linear_fit_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
