module

public import RKCert.ReviewedNative.SDIRK8ClockTensorQ17Q18SourceRead
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! Weighted reads of the original shifted tensor. Both offsets
stay explicit: the inner offset counts atoms of one band and
the outer offset counts full bands. A coefficient of an atom
uses just a signed diagonal literal and one binomial antidiagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial RegularClock.KroneckerSource
open IntegerPolyRootReplay (ZP)
open scoped BigOperators

variable {R : Type*} [CommRing R]

noncomputable def shiftedClockLeft (u c : R) : (R[X])[X] := X+C (C (u+c))
noncomputable def shiftedClockRight (u c : R) : (R[X])[X] := C (C u)*(X+C (C c))

noncomputable def shiftedStockTensor (u c : R) (i : ℕ) (T : List (List ZP)) : (R[X])[X] :=
  (shiftedClockRight u c)^i*
    tensorValue (C (X:R[X])) (shiftedClockLeft u c) (shiftedClockRight u c) T

theorem shifted_stock_tensor_append (u c : R) (i : ℕ) (T U : List (List ZP)) :
    shiftedStockTensor u c i (T++U)=
      shiftedStockTensor u c i T+shiftedStockTensor u c (i+T.length) U := by
  simp only [shiftedStockTensor,tensor_value_append,mul_add,pow_add,mul_assoc]

noncomputable def shiftedInnerAtom (u c : R) (i j : ℕ) (p : ZP) : (R[X])[X] :=
  C (IntegerPolyRootReplay.eval p (X:R[X]))*(shiftedClockRight u c)^i*(shiftedClockLeft u c)^j

noncomputable def shiftedInnerAtoms (u c : R) (i : ℕ) : ℕ → List ZP → (R[X])[X]
  | _,[]=>0
  | j,p::ps=>shiftedInnerAtom u c i j p+shiftedInnerAtoms u c i (j+1) ps

private theorem shifted_inner_atoms_horner (u c : R) (i j : ℕ) (row : List ZP) :
    shiftedInnerAtoms u c i j row=
      (shiftedClockRight u c)^i*(shiftedClockLeft u c)^j*
        horner (shiftedClockLeft u c) (row.map (fun p=>IntegerPolyRootReplay.eval p (C (X:R[X])))) := by
  induction row generalizing j with
  | nil=>simp only [shiftedInnerAtoms,List.map_nil,horner,mul_zero]
  | cons p row ih=>
    rw [shiftedInnerAtoms,List.map_cons,horner,ih]
    simp only [shiftedInnerAtom,pow_succ,
      ←IntegerPolyRootReplay.Kronecker.map_horner (C:R[X]→+*(R[X])[X])]
    ring

theorem shifted_stock_single_band (u c : R) (i : ℕ) (row : List ZP) :
    shiftedStockTensor u c i [row]=shiftedInnerAtoms u c i 0 row := by
  simp only [shifted_inner_atoms_horner,shiftedStockTensor,tensorValue,List.map_cons,List.map_nil,
    horner,mul_zero,add_zero,pow_zero,mul_one]

noncomputable def shiftedAtomWeight (u c : R) (i j k : ℕ) : R :=
  u^i*∑ x∈Finset.antidiagonal k,
    (c^(i-x.1)*(Nat.choose i x.1:R))*((u+c)^(j-x.2)*(Nat.choose j x.2:R))

private theorem shifted_atom_coeff_polynomial (p : R[X]) (u c : R) (i j k d : ℕ) :
    ((C p*(C (C u)*(X+C (C c)))^i*(X+C (C (u+c)))^j).coeff k).coeff d=
      p.coeff d*shiftedAtomWeight u c i j k := by
  let A : (R[X])[X] := (X+C (C c))^i
  let B : (R[X])[X] := (X+C (C (u+c)))^j
  have form :
      C p*(C (C u)*(X+C (C c)))^i*(X+C (C (u+c)))^j=
        C (p*C (u^i))*(A*B) := by
    simp only [A,B,mul_pow,map_mul,map_pow]
    ac_rfl
  have read : (A*B).coeff k=C (∑ x∈Finset.antidiagonal k,
      (c^(i-x.1)*(Nat.choose i x.1:R))*((u+c)^(j-x.2)*(Nat.choose j x.2:R))) := by
    rw [coeff_mul,map_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [A,B,coeff_X_add_C_pow,map_mul,map_pow,map_natCast]
  rw [form,coeff_C_mul,read,coeff_mul_C,coeff_mul_C,shiftedAtomWeight,mul_assoc]

theorem shifted_inner_atom_coeff (u c : R) (i j k d : ℕ) (p : ZP) :
    ((shiftedInnerAtom u c i j p).coeff k).coeff d=
      (p.getD d 0:R)*shiftedAtomWeight u c i j k := by
  unfold shiftedInnerAtom shiftedClockLeft shiftedClockRight
  rw [shifted_atom_coeff_polynomial,integer_horner_X_coefficient]

noncomputable def shiftedInnerCoeffSum (u c : R) (i k d : ℕ) : ℕ → List ZP → R
  | _,[]=>0
  | j,p::ps=>(p.getD d 0:R)*shiftedAtomWeight u c i j k+
      shiftedInnerCoeffSum u c i k d (j+1) ps

theorem shifted_inner_coeff_sum_append (u c : R) (i k d j : ℕ) (p q : List ZP) :
    shiftedInnerCoeffSum u c i k d j (p++q)=
      shiftedInnerCoeffSum u c i k d j p+shiftedInnerCoeffSum u c i k d (j+p.length) q := by
  induction p generalizing j with
  | nil=>simp only [List.nil_append,List.length_nil,shiftedInnerCoeffSum,Nat.add_zero,zero_add]
  | cons a p ih=>
    have e : j+1+p.length=j+(p.length+1) := by omega
    simp only [List.cons_append,shiftedInnerCoeffSum,List.length_cons,ih,e,add_assoc]

theorem shifted_inner_atoms_coeff (u c : R) (i j k d : ℕ) (row : List ZP) :
    ((shiftedInnerAtoms u c i j row).coeff k).coeff d=shiftedInnerCoeffSum u c i k d j row := by
  induction row generalizing j with
  | nil=>simp only [shiftedInnerAtoms,shiftedInnerCoeffSum,coeff_zero]
  | cons p row ih=>simp only [shiftedInnerAtoms,shiftedInnerCoeffSum,coeff_add,shifted_inner_atom_coeff,ih]

noncomputable def shiftedTensorCoeffSum (u c : R) (k d : ℕ) : ℕ → List (List ZP) → R
  | _,[]=>0
  | i,row::rows=>shiftedInnerCoeffSum u c i k d 0 row+shiftedTensorCoeffSum u c k d (i+1) rows

theorem shifted_tensor_coeff_sum_append (u c : R) (i k d : ℕ) (T U : List (List ZP)) :
    shiftedTensorCoeffSum u c k d i (T++U)=
      shiftedTensorCoeffSum u c k d i T+shiftedTensorCoeffSum u c k d (i+T.length) U := by
  induction T generalizing i with
  | nil=>simp only [List.nil_append,List.length_nil,shiftedTensorCoeffSum,Nat.add_zero,zero_add]
  | cons row T ih=>
    have e : i+1+T.length=i+(T.length+1) := by omega
    simp only [List.cons_append,shiftedTensorCoeffSum,List.length_cons,ih,e,add_assoc]

theorem shifted_stock_tensor_coeff (u c : R) (i k d : ℕ) (T : List (List ZP)) :
    ((shiftedStockTensor u c i T).coeff k).coeff d=shiftedTensorCoeffSum u c k d i T := by
  induction T generalizing i with
  | nil=>simp only [shiftedStockTensor,tensorValue,List.map_nil,horner,mul_zero,coeff_zero,shiftedTensorCoeffSum]
  | cons row T ih=>
    change ((shiftedStockTensor u c i ([row]++T)).coeff k).coeff d=_
    rw [shifted_stock_tensor_append,coeff_add,coeff_add,shifted_stock_single_band,shifted_inner_atoms_coeff]
    change shiftedInnerCoeffSum u c i k d 0 row+((shiftedStockTensor u c (i+1) T).coeff k).coeff d=
        shiftedInnerCoeffSum u c i k d 0 row+shiftedTensorCoeffSum u c k d (i+1) T
    rw [ih]

theorem shifted_stock_tensor_chart_coeff (u c : R) (i n k : ℕ) (hk : k≤n) (T : List (List ZP)) :
    (((shiftedStockTensor u c i T).comp (C (X:R[X])*X)).coeff k).coeff n=
      shiftedTensorCoeffSum u c k (n-k) i T := by
  rw [comp_C_mul_X_coeff,coeff_mul_X_pow',if_pos hk,shifted_stock_tensor_coeff]

theorem shifted_stock_tensor_chart_coeff_above (u c : R) (i n k : ℕ) (hk : n<k)
    (T : List (List ZP)) :
    (((shiftedStockTensor u c i T).comp (C (X:R[X])*X)).coeff k).coeff n=0 := by
  rw [comp_C_mul_X_coeff,coeff_mul_X_pow',if_neg (Nat.not_le_of_lt hk)]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
