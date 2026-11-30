module
public import SDIRKSevenCoprimeResultantTransfer
public import SDIRKSevenMixedMinorReceipt
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Native exact nonzero fiber minor for the actual degree-30 mixed chart -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.CoefficientResultant
open scoped Matrix BigOperators

noncomputable section

open RKResearch.SDIRKSeven.MixedMinorReceipt

def mixedFiberDenCoeffs : Fin 25 → ℤ := fun i => denList[i.val]!
def mixedSpectralCoeffs : Fin 31 → ℤ := fun i => spectralList[i.val]!

/-- Residue map for the degree-preserving calculation. -/
def mixedResidue13 : ℤ →+* ZMod 13 := Int.castRingHom (ZMod 13)

theorem mixed_mod13_degrees :
    mixedResidue13 (mixedSpectralCoeffs (Fin.last 30))≠0 ∧
      mixedResidue13 (mixedFiberDenCoeffs (Fin.last 24))≠0 := by
  decide +kernel

private def hornerInt {R : Type*} [Ring R] (t : R) : List ℤ → R
  | [] => 0
  | a::l => (a:R)+t*hornerInt t l

private theorem hornerInt_add {R : Type*} [Ring R] (t : R) (a b : List ℤ) :
    hornerInt t (addLists a b)=hornerInt t a+hornerInt t b := by
  induction a generalizing b with
  | nil => simp [addLists,hornerInt]
  | cons x a ih =>
    cases b with
    | nil => simp [addLists,hornerInt]
    | cons y b => simp only [addLists,hornerInt,Int.cast_add,ih,mul_add]; abel

private theorem hornerInt_scale {R : Type*} [CommRing R] (t : R) (c : ℤ) (a : List ℤ) :
    hornerInt t (scaleList c a)=(c:R)*hornerInt t a := by
  induction a with
  | nil => simp [scaleList,hornerInt]
  | cons x a ih =>
    change ((c*x:ℤ):R)+t*hornerInt t (scaleList c a) =
      (c:R)*((x:R)+t*hornerInt t a)
    rw [ih,Int.cast_mul]
    ring

private theorem hornerInt_mul {R : Type*} [CommRing R] (t : R) (a b : List ℤ) :
    hornerInt t (mulLists a b)=hornerInt t a*hornerInt t b := by
  induction a with
  | nil => simp [mulLists,hornerInt]
  | cons x a ih =>
    rw [mulLists,hornerInt_add,hornerInt_scale,hornerInt,hornerInt,Int.cast_zero,zero_add,ih]
    ring

private theorem ofFn_int_horner {R : Type*} [Ring R] [DecidableEq R] (l : List ℤ) :
    Polynomial.ofFn l.length (fun i ↦ (l[i.val]! : R)) =
      hornerInt (Polynomial.X : Polynomial R) l := by
  induction l with
  | nil => simp [hornerInt]
  | cons a l ih =>
    rw [hornerInt, ← ih, ← Polynomial.C_eq_intCast]
    ext j
    rw [Polynomial.coeff_add]
    cases j with
    | zero =>
      have hj : 0 < (a::l).length := by simp
      calc
        _ = (a:R) := Polynomial.ofFn_coeff_eq_val_of_lt _ hj
        _ = _ := by simp only [Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero]
    | succ j =>
      rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero j), Polynomial.coeff_X_mul, zero_add]
      by_cases hj : j<l.length
      · have ht : j.succ<(a::l).length := Nat.succ_lt_succ hj
        have p := Polynomial.ofFn_coeff_eq_val_of_lt (fun i => ((a::l)[i.val]! : R)) ht
        have q := Polynomial.ofFn_coeff_eq_val_of_lt (fun i => (l[i.val]! : R)) hj
        exact p.trans q.symm
      · have ht : (a::l).length≤j.succ := Nat.succ_le_succ (Nat.le_of_not_gt hj)
        exact (Polynomial.ofFn_coeff_eq_zero_of_ge _ ht).trans
          (Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj)).symm

theorem mixed_mod13_coprime :
    IsCoprime
      (Polynomial.ofFn 31 (fun i => mixedResidue13 (mixedSpectralCoeffs i)))
      (Polynomial.ofFn 25 (fun i => mixedResidue13 (mixedFiberDenCoeffs i))) := by
  let x : Polynomial (ZMod 13) := Polynomial.X
  have e := congrArg (hornerInt x) checked_integer_bezout
  rw [hornerInt_add,hornerInt_add,hornerInt_mul,hornerInt_mul,hornerInt_scale] at e
  have q : ((13:ℤ):Polynomial (ZMod 13))=0 := by
    rw [← Polynomial.C_eq_intCast, show ((13:ℤ):ZMod 13)=0 by decide +kernel, map_zero]
  have one : hornerInt x [1] = 1 := by simp [hornerInt]
  rw [q,zero_mul,add_zero,one] at e
  refine ⟨hornerInt x bezoutF,hornerInt x bezoutD,?_⟩
  change hornerInt x bezoutF *
      Polynomial.ofFn spectralList.length (fun i ↦ (spectralList[i.val]! : ZMod 13))
    + hornerInt x bezoutD *
      Polynomial.ofFn denList.length (fun i ↦ (denList[i.val]! : ZMod 13)) = 1
  rw [ofFn_int_horner,ofFn_int_horner]
  exact e
variable {K : Type*} [Field K] [CharZero K]

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The actual integer coefficient lists have no common root in any
characteristic-zero field. No candidate horizon needs good reduction. -/
theorem no_common_mixed_list_roots (z : K) :
    ¬ (evalCoeffs (fun i => (mixedSpectralCoeffs i:K)) z=0 ∧
      evalCoeffs (fun i => (mixedFiberDenCoeffs i:K)) z=0) :=
  no_common_root_of_residue_coprime (F:=ZMod 13) (R:=ℤ) (K:=K) (d:=30) (e:=24)
    mixedSpectralCoeffs mixedFiberDenCoeffs
    (by decide) (by decide) mixedResidue13 (Int.castRingHom K) Int.cast_injective
    mixed_mod13_degrees.1 mixed_mod13_degrees.2 mixed_mod13_coprime z

#print axioms mixed_mod13_coprime
#print axioms no_common_mixed_list_roots

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
