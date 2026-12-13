module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TapePrefix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0StrictBank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The original r1 comparison uses 116 separate scalar slots
on the two paid 29-entry slices. No third tape is constructed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

def quadraticW0R1Omega (q : Fin 4→ℤ) : Fin 4→ℤ :=
  ![-q 1-q 3,-9*q 0-q 2,q 1+9*q 3,q 0+q 2]

def quadraticW0R1Mix (d h : Fin 4→ℤ) (k : Fin 4) : ℤ :=
  4*d k-quadraticW0R1Omega d k+12*h k+4*quadraticW0R1Omega h k

def QuadraticW0R1LinearSlotFit (k : Fin 4) (i : Fin 29) : Prop :=
  quadraticW0R1Mix (fun j=>(quadraticW0R2BareD j).getD i.val 0)
    (fun j=>(quadraticW0R1BareH j).getD i.val 0) k=
      (quadraticW0R1OuterScale:ℤ)*quadraticW0R1SmallNumerator i k

private def r1Radical {R : Type*} [CommRing R] (z : R) (q : Fin 4→R) : R :=
  q 0+q 1*z+q 2*z^2+q 3*z^3

private theorem r1_scalar_read {R : Type*} [CommRing R] (z : R)
    (hz : z^4=10*z^2-1) (d h : Fin 4→ℤ) :
    (4-(z^3-9*z))*r1Radical z (fun k=>(d k:R))+
      (12+4*(z^3-9*z))*r1Radical z (fun k=>(h k:R))=
      r1Radical z (fun k=>(quadraticW0R1Mix d h k:R)) := by
  have wd:=quadratic_r0_omega_stencil z (d 0:R) (d 1:R) (d 2:R) (d 3:R) hz
  have wh:=quadratic_r0_omega_stencil z (h 0:R) (h 1:R) (h 2:R) (h 3:R) hz
  have h0 : (quadraticW0R1Mix d h 0:R)=4*(d 0:R)-(-(d 1:R)-(d 3:R))+12*(h 0:R)+4*(-(h 1:R)-(h 3:R)) := by
    change ((4*d 0-(-d 1-d 3)+12*h 0+4*(-h 1-h 3):ℤ):R)=_
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  have h1 : (quadraticW0R1Mix d h 1:R)=4*(d 1:R)-(-9*(d 0:R)-(d 2:R))+12*(h 1:R)+4*(-9*(h 0:R)-(h 2:R)) := by
    change ((4*d 1-(-9*d 0-d 2)+12*h 1+4*(-9*h 0-h 2):ℤ):R)=_
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  have h2 : (quadraticW0R1Mix d h 2:R)=4*(d 2:R)-((d 1:R)+9*(d 3:R))+12*(h 2:R)+4*((h 1:R)+9*(h 3:R)) := by
    change ((4*d 2-(d 1+9*d 3)+12*h 2+4*(h 1+9*h 3):ℤ):R)=_
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  have h3 : (quadraticW0R1Mix d h 3:R)=4*(d 3:R)-((d 0:R)+(d 2:R))+12*(h 3:R)+4*((h 0:R)+(h 2:R)) := by
    change ((4*d 3-(d 0+d 2)+12*h 3+4*(h 0+h 2):ℤ):R)=_
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  simp only [r1Radical,h0,h1,h2,h3]
  linear_combination -wd+4*wh

private theorem r1_getD_zero (p : QuadraticTimeTapes) (len : ∀ k : Fin 4,(p k).length=29)
    (k : Fin 4) (j : ℕ) (h : ¬j<29) : (p k).getD j 0=0 := by
  have e : (p k)[j]?=none :=
    List.getElem?_eq_none_iff.mpr (by rw [len k]; exact Nat.le_of_not_gt h)
  rw [List.getD_eq_getElem?_getD,e,Option.getD_none]

theorem quadratic_w0_r1_linear_poly_fit {K : Type*} [CommRing K] (z : K)
    (hz : z^4=10*z^2-1) (fit : ∀ (k : Fin 4) (i : Fin 29),QuadraticW0R1LinearSlotFit k i) :
    C (4-(z^3-9*z))*quadraticTapeRead (X:K[X]) (C z) quadraticW0R2BareD+
      C (12+4*(z^3-9*z))*quadraticTapeRead X (C z) quadraticW0R1BareH=
      C (quadraticW0R1OuterScale:K)*quadraticTapeRead X (C z) quadraticW0R1SmallTape := by
  ext j
  simp only [coeff_add,coeff_C_mul,quadratic_tape_poly_coeff]
  let D (k : Fin 4):=(quadraticW0R2BareD k).getD j 0
  let H (k : Fin 4):=(quadraticW0R1BareH k).getD j 0
  let N (k : Fin 4):=(quadraticW0R1SmallTape k).getD j 0
  change (4-(z^3-9*z))*r1Radical z (fun k=>(D k:K))+
      (12+4*(z^3-9*z))*r1Radical z (fun k=>(H k:K))=
      (quadraticW0R1OuterScale:K)*r1Radical z (fun k=>(N k:K))
  rw [r1_scalar_read z hz D H]
  have h (k : Fin 4) :
      (quadraticW0R1Mix D H k:K)=(quadraticW0R1OuterScale:K)*(N k:K) := by
    by_cases hj : j<29
    · let i : Fin 29:=⟨j,hj⟩
      have e : quadraticW0R1Mix D H k=(quadraticW0R1OuterScale:ℤ)*quadraticW0R1SmallNumerator i k :=
        fit k i
      have hn : N k=quadraticW0R1SmallNumerator i k := by
        simp only [N,quadraticW0R1SmallTape,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
          dite_eq_left hj,Option.getD_some]
        rfl
      rw [e,Int.cast_mul,Int.cast_natCast,hn]
    · have hd : D=(fun _=>0) :=
        funext (fun l=>r1_getD_zero quadraticW0R2BareD quadratic_w0_r2_bare_D_length l j hj)
      have hh : H=(fun _=>0) :=
        funext (fun l=>r1_getD_zero quadraticW0R1BareH quadratic_w0_r1_bare_H_length l j hj)
      have hn : N k=0 := r1_getD_zero quadraticW0R1SmallTape quadratic_w0_r1_small_tape_length k j hj
      rw [hd,hh,hn]
      fin_cases k <;> simp [quadraticW0R1Mix,quadraticW0R1Omega]
  simp only [r1Radical,h]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
