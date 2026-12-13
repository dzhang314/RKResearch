module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTerminalTape
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockReferenceData
public import RKCert.ReviewedNative.IntegerPackedExprLowPrefix
import all RKCert.ReviewedNative.IntegerPackedExprLowPrefix
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSparseTime
import Mathlib.Data.List.GetD

@[expose] public section

/-! An exact signed rail from a width-checked packed congruence
and an independently proved size bound. No bound or congruence
on the actual terminal tape is asserted in this file. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (ZP)

theorem quadratic_double_exact_list_of_low_packed (B n : ℕ) (p q : ZP)
    (hp : p.length=n) (hq : q.length=n)
    (small : IntegerPolyRootReplay.Packing.norm p+IntegerPolyRootReplay.Packing.norm q<B)
    (packed : (B:ℤ)^n∣IntegerPolyRootReplay.eval p (B:ℤ)-IntegerPolyRootReplay.eval q (B:ℤ)) :
    p=q := by
  let d := IntegerPolyRootReplay.sub p q
  have sz : IntegerPolyRootReplay.Packing.norm d<B :=
    (IntegerPolyRootReplay.Packing.norm_sub p q).trans_lt small
  have rd : (B:ℤ)^n∣IntegerPolyRootReplay.eval d (B:ℤ) := by
    simpa only [d,IntegerPolyRootReplay.eval_sub] using packed
  have factor := IntegerPolyRootReplay.Packing.eval_has_low_factor (X:ℤ[X]) n d sz rd
  have div : (X:ℤ[X])^n∣IntegerPolyRootReplay.eval d (X:ℤ[X]) :=
    ⟨IntegerPolyRootReplay.eval (d.drop n) (X:ℤ[X]),factor⟩
  apply List.ext_getElem (hp.trans hq.symm)
  intro j jp jq
  have jn : j<n := hp ▸ jp
  have h := X_pow_dvd_iff.mp div j jn
  simp only [d,IntegerPolyRootReplay.eval_sub,coeff_sub,double_sparse_polynomial_atom_coeff,
    Int.cast_id,sub_eq_zero] at h
  simpa only [List.getD_eq_getElem p 0 jp,List.getD_eq_getElem q 0 jq] using h

def quadraticDoubleTerminalZeroR : ZP :=
  List.ofFn (fun j : Fin 6 => (quadraticDoubleLiteralTerminalTape 0 j).r)

def quadraticDoubleTerminalRefZeroR : ZP :=
  [0,0,0,0,0,quadraticDoubleRefZero.r]

theorem quadratic_double_terminal_zero_r_width : quadraticDoubleTerminalZeroR.length=6 :=
  List.length_ofFn

private theorem double_terminal_ofFn_read_five (f : Fin 6→ℤ) :
    (List.ofFn f).getD 5 0=f (5:Fin 6) := by
  have h : (5:ℕ)<6 := Nat.lt_succ_self 5
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left h,Option.getD_some]
  rfl

theorem quadratic_double_terminal_zero_r_get :
    quadraticDoubleTerminalZeroR.getD 5 0=(quadraticDoubleLiteralTerminalTape 0 (5:Fin 6)).r :=
  double_terminal_ofFn_read_five (fun j : Fin 6 => (quadraticDoubleLiteralTerminalTape 0 j).r)

theorem quadratic_double_terminal_ref_zero_r_get :
    quadraticDoubleTerminalRefZeroR.getD 5 0=quadraticDoubleRefZero.r := rfl

/-- One exact terminal fit. The signed norm includes both the
actual and reference lists. The packed difference is required
to vanish modulo the full sixth radix power, not only at the
last digit, so no lower-slot vanishing is assumed. -/
theorem quadratic_double_terminal_zero_r_of_packed (B : ℕ)
    (small : IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalZeroR+
      IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalRefZeroR<B)
    (packed : (IntegerPolyRootReplay.eval quadraticDoubleTerminalZeroR (B:ℤ)-
      IntegerPolyRootReplay.eval quadraticDoubleTerminalRefZeroR (B:ℤ))%((B:ℤ)^6)=0) :
    (quadraticDoubleLiteralTerminalTape 0 (5:Fin 6)).r=quadraticDoubleRefZero.r := by
  have e := quadratic_double_exact_list_of_low_packed B 6 quadraticDoubleTerminalZeroR
    quadraticDoubleTerminalRefZeroR quadratic_double_terminal_zero_r_width rfl small
    (Int.dvd_iff_emod_eq_zero.mpr packed)
  exact quadratic_double_terminal_zero_r_get.symm.trans
    ((congrArg (fun p : ZP => p.getD 5 0) e).trans quadratic_double_terminal_ref_zero_r_get)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
