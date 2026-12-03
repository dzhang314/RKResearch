module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
public import RKCert.ReviewedNative.ScalarFibreReduction
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Check one inverse on an entire reduced diagonal fibre by a packed identity over the integers. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.DenseUnit
open Polynomial
local notation "val" => RKResearch.Certified.IntegerPolyRootReplay.eval

theorem hom_horner {K S : Type*} [CommRing K] [CommRing S] (f : K →+* S) (d : ZP) (g : K) :
    f (val d g) = val d (f g) := by
  induction d with
  | nil => exact map_zero f
  | cons a d ih => simp only [IntegerPolyRootReplay.eval,map_add,map_intCast,map_mul,ih]

theorem horner_top (l : ZP) (a : ℤ) (ha : a ≠ 0) :
    (val (l++[a]) (X:ℤ[X])).natDegree = l.length ∧
      (val (l++[a]) (X:ℤ[X])).leadingCoeff = a := by
  induction l with
  | nil =>
    change ((a:ℤ[X]) + X*0).natDegree = 0 ∧ ((a:ℤ[X]) + X*0).leadingCoeff = a
    have hc : (a:ℤ[X]) = C a := by simpa only [Int.cast_id] using (Polynomial.C_eq_intCast (R:=ℤ) a).symm
    simp only [mul_zero,add_zero,hc]
    exact ⟨natDegree_C _,leadingCoeff_C _⟩
  | cons r l ih =>
    let F : ℤ[X] := val (l++[a]) X
    have hF : F ≠ 0 := by
      intro e
      exact ha (ih.2.symm.trans (show F.leadingCoeff=0 by rw [e,leadingCoeff_zero]))
    have hdeg : (X*F).natDegree = l.length + 1 := (natDegree_X_mul hF).trans (congrArg (· + 1) ih.1)
    have lt : (r:ℤ[X]).natDegree < (X*F).natDegree := by rw [natDegree_intCast,hdeg]; omega
    change ((r:ℤ[X])+X*F).natDegree = l.length+1 ∧ ((r:ℤ[X])+X*F).leadingCoeff = a
    refine ⟨(natDegree_add_eq_right_of_natDegree_lt lt).trans hdeg, ?_⟩
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree lt),mul_comm (X:ℤ[X]) F,leadingCoeff_mul_X]
    exact ih.2

def inverseCheck (p : ℤ) (D W A B J : ZP) (base : ℕ) : Bool :=
  equalCheck base (.plus (.times (.atom A) (.atom D)) (.times (.atom B) (.atom W)))
    (.plus (.atom [1]) (.coeff p (.atom J)))

theorem nonzero_at_root {S K : Type*} [CommRing S] [IsDomain S] [Field K] [CharZero K]
    (D W A B J low : ZP) (a p : ℤ) {base : ℕ} (repr : D=low++[a]) (positive : low.length ≠ 0)
    (leading : (a:S) ≠ 0) (char : (p:S)=0) (cert : inverseCheck p D W A B J base = true)
    (g : K) (root : val D g=0) : val W g ≠ 0 := by
  let ρ := Int.castRingHom S
  let ι := Int.castRingHom K
  have topo := horner_top low a (fun e => leading (by rw [e,Int.cast_zero]))
  rw [← repr] at topo
  have et (f : ZP) : (val f (X:ℤ[X])).eval₂ ι g = val f g := by
    change (eval₂RingHom ι g) (val f X)=_
    rw [hom_horner]
    simp
  have mt (f : ZP) : (val f (X:ℤ[X])).map ρ = val f (X:S[X]) := by
    change (mapRingHom ρ) (val f X) = _
    rw [hom_horner]
    simp
  have pz : (p:S[X])=0 := by rw [← Polynomial.C_eq_intCast,char,map_zero]
  have h := eq_of_packed (X:S[X]) (show equalCheck _ _ _ = true from cert)
  simp only [read,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero,pz,zero_mul] at h
  have inv : (val D (X:ℤ[X])).map ρ ∣ 1 - val B (X:S[X]) * (val W (X:ℤ[X])).map ρ := by
    rw [mt,mt]
    refine ⟨val A X, ?_⟩
    rw [← h,add_sub_cancel_right,mul_comm]
  rw [← et W]
  exact Graded.ScalarFibreReduction.eval_ne_zero_of_reduced_inverse ρ ι Int.cast_injective
    _ _ (topo.1.trans_ne positive) (by rw [topo.2]; exact leading) _ inv g (by rw [et,root])

end RKResearch.Certified.IntegerPolyRootReplay.Packing.DenseUnit
