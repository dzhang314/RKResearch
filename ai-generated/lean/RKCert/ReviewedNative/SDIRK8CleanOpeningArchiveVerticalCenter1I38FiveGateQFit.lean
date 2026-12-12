module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38GateQWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38CofactorWindow
import Mathlib.Tactic.Ring

@[expose] public section

/-! On the exact five-slot candidate the clipped bank's two
double factors are structural. Only raw gate coefficients 2, 3
and 4 remain to be checked. The literal q windows are retained. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial ArchiveQ0
open VerticalCenter2Model (rawGate)
open VerticalCenter1Model (centerOneCubic center_one_cofactor_first_path_Xsq)
open VerticalCenter1Sparse (centerOneRawReducedQ)

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem i38_five_gate_q_windows_fit (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (r : Fin 4→A01Window)
    (rf : ∀i,A01WindowFits a u w (i38CofactorWidth i) (r i)
      (archiveRawNormalizedR (i38FiveActualPath a u w 0) (i38FiveActualPath a u w 1)
        (i38FiveActualPath a u w 2) i)) :
    let P:=i38FiveActualPath a u w
    (X:R[X])^2∣rawGate (P 0) (P 1) (P 2) ∧
    A01WindowFits a u w 5 (i38RawGateWindow i38FivePathWindow r) (rawGate (P 0) (P 1) (P 2)) ∧
    ∀i,A01WindowFits a u w 5 (i38RawQWindow i38FivePathWindow r i)
      (centerOneRawReducedQ (P 0) (P 1) (P 2) i) := by
  let G:=centerOneI38FiveDiagonal a u w
  let d:=centerOneI38ScaleRead a u w
  let V:=C (1:R)+C (d^2)*X
  have g₀ : G.coeff 0=a := center_one_five_diagonal_constant a u w inverse
  have g₁ : G.coeff 1=a^2*d^2 := center_one_five_diagonal_first a u w inverse clean cubic
  have v₀ : V.coeff 0=1 := by
    simp only [V,coeff_add,coeff_C_zero,coeff_C_mul,coeff_X_zero,mul_zero,add_zero]
  have v₁ : V.coeff 1=d^2 := by
    simp only [V,coeff_add,coeff_C_succ,coeff_C_mul,coeff_X_one,zero_add,mul_one]
  have gV : G.coeff 1=a^2*V.coeff 1 := by rw [v₁]; exact g₁
  obtain ⟨r₀,r₁⟩:=center_one_cofactor_first_path_Xsq u a G V clean cubic g₀ v₀ gV
  have gd : (X:R[X])^2∣rearGuard V := by
    have l : V-1=(X:R[X])*C (d^2) := by
      simp only [V,C_1]
      ring
    refine ⟨V^3*(C (d^2))^2*(V-2),?_⟩
    rw [rearGuard,l]
    ring
  have z : (X:R[X])^2∣rawGate G (C u) V := by
    change (X:R[X])^2∣archiveRawNormalizedR G (C u) V 0*archiveRawNormalizedR G (C u) V 3-
      archiveRawNormalizedR G (C u) V 1*archiveRawNormalizedR G (C u) V 2
    exact dvd_sub (r₀.mul_right _) (r₁.mul_right _)
  exact ⟨z,i38_gate_q_windows_fit a u w inverse clean cubic i38FivePathWindow
    (i38FiveActualPath a u w) r (i38_five_path_window_fits a u w inverse clean cubic)
    rf r₀ r₁ gd⟩

theorem i38_five_gate_window_zero (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (r : Fin 4→A01Window)
    (rf : ∀i,A01WindowFits a u w (i38CofactorWidth i) (r i)
      (archiveRawNormalizedR (i38FiveActualPath a u w 0) (i38FiveActualPath a u w 1)
        (i38FiveActualPath a u w 2) i))
    (zero : ∀k : Fin 3,A01SameAtCommonScale (i38RawGateWindow i38FivePathWindow r (k.val+2))
      (a01ScaledCast 0)) :
    let P:=i38FiveActualPath a u w
    (X:R[X])^5∣rawGate (P 0) (P 1) (P 2) := by
  obtain ⟨z,f,_⟩:=i38_five_gate_q_windows_fit a u w inverse clean cubic r rf
  apply X_pow_dvd_iff.mpr
  intro j hj
  by_cases h : j<2
  · exact X_pow_dvd_iff.mp z j h
  · let k : Fin 3:=⟨j-2,by omega⟩
    have check:=zero k
    have eq : k.val+2=j := Nat.sub_add_cancel (not_lt.mp h)
    rw [eq] at check
    rw [←f j hj]
    exact (a01_same_at_common_scale_read a u w inverse clean cubic _ _ check).trans
      (by rw [a01_unit_read_cast,Int.cast_zero])

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
