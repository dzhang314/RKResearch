module

public import RKCert.ReviewedNative.SDIRK8ClockTensorQ18QuadraticFirst
public import RKCert.ReviewedNative.SDIRK8ClockTensorQ18Triangle
public import RKCert.ReviewedNative.SDIRK8ValuationClockP17
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the signed low diagonal coefficients directly from the
original singleton bands at offsets 17 and 18. The two inner
atoms in q17 have distinct weights; the shifted coefficient
from its second atom is retained. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial RegularClock RegularClock.KroneckerSource
open IntegerPolyRootReplay (ZP)

variable {R : Type*} [CommRing R]

/-- Positive-degree entries are read without evaluating the
unused suffix of an integer Horner atom. -/
theorem integer_horner_X_coefficient (p : ZP) (i : ℕ) :
    (IntegerPolyRootReplay.eval p (X:R[X])).coeff i=(p.getD i 0:R) := by
  induction p generalizing i with
  | nil=>rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih=>
    have ca : (a:R[X])=C (a:R) := (Polynomial.C_eq_intCast (R:=R) a).symm
    cases i with
    | zero=>rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ j=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih j

def canonicalQ17Atom (next : Bool) : ZP :=
  SymmetricSource.q17.getD (if next then 1 else 0) []

def canonicalQ18Atom : ZP := SymmetricSource.q18.getD 0 []

private theorem q17_atoms : SymmetricSource.q17=[canonicalQ17Atom false,canonicalQ17Atom true] := rfl
private theorem q18_atom : SymmetricSource.q18=[canonicalQ18Atom] := rfl

def q17OriginalHeads : Bool → Fin 4 → ℤ
  | false => ![39936,-11211520,1514869952,-131287335168]
  | true => ![-22464,6442368,-890200704,78987663360]

private theorem q17_atom_low_coeff (next : Bool) (j : Fin 4) :
    (IntegerPolyRootReplay.eval (canonicalQ17Atom next) (X:R[X])).coeff j.val=
      (q17OriginalHeads next j:R) := by
  have h : (canonicalQ17Atom next).getD j.val 0=q17OriginalHeads next j := by
    cases next <;> fin_cases j <;> rfl
  rw [integer_horner_X_coefficient,h]

private theorem q18_atom_low_coeff (j : Fin 4) :
    (IntegerPolyRootReplay.eval canonicalQ18Atom (X:R[X])).coeff j.val=q18OriginalHead R j := by
  rw [integer_horner_X_coefficient]
  fin_cases j
  · change ((832:ℤ):R)=832
    simp only [Int.cast_ofNat]
  · change ((-243200:ℤ):R)=-243200
    simp only [Int.cast_neg,Int.cast_ofNat]
  · change ((34270976:ℤ):R)=34270976
    simp only [Int.cast_ofNat]
  · change ((-3102883840:ℤ):R)=-3102883840
    simp only [Int.cast_neg,Int.cast_ofNat]

noncomputable def canonicalQ17QuadShift (u c : R) : (R[X])[X] :=
  let a : (R[X])[X]:=X+C (C (u+c))
  let b : (R[X])[X]:=C (C u)*(X+C (C c))
  b^17*tensorValue (C (X:R[X])) a b [SymmetricSource.q17]

private theorem q17_shift_form (u c : R) :
    canonicalQ17QuadShift u c=
      C (IntegerPolyRootReplay.eval (canonicalQ17Atom false) (X:R[X]))*(C (C u)*(X+C (C c)))^17+
      (C (IntegerPolyRootReplay.eval (canonicalQ17Atom true) (X:R[X]))*
        (C (C u)*(X+C (C c)))^17)*(X+C (C (u+c))) := by
  unfold canonicalQ17QuadShift
  rw [q17_atoms]
  simp only [tensorValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,
    ←IntegerPolyRootReplay.Kronecker.map_horner (C:R[X]→+*(R[X])[X])]
  ring

/-- Exact q17 before the chart substitution W=tY. There is no
modular reduction in either coefficient variable. -/
theorem canonical_q17_shift_low_coeff (u c : R) (j : Fin 4) (k : ℕ) :
    ((canonicalQ17QuadShift u c).coeff k).coeff j.val=
      ((q17OriginalHeads false j:R)+(u+c)*(q17OriginalHeads true j:R))*
        (u^17*(c^(17-k)*(Nat.choose 17 k:R)))+
      (if 0<k then (q17OriginalHeads true j:R)*
        (u^17*(c^(17-(k-1))*(Nat.choose 17 (k-1):R))) else 0) := by
  let B : (R[X])[X]:=(C (C u)*(X+C (C c)))^17
  let p : R[X]:=IntegerPolyRootReplay.eval (canonicalQ17Atom false) (X:R[X])
  let q : R[X]:=IntegerPolyRootReplay.eval (canonicalQ17Atom true) (X:R[X])
  have hp : ((C p*B).coeff k).coeff j.val=(q17OriginalHeads false j:R)*
      (u^17*(c^(17-k)*(Nat.choose 17 k:R))) := by
    dsimp only [B,p]
    rw [coeff_one_inner_atom,q17_atom_low_coeff]
  have hq (m : ℕ) : ((C q*B).coeff m).coeff j.val=(q17OriginalHeads true j:R)*
      (u^17*(c^(17-m)*(Nat.choose 17 m:R))) := by
    dsimp only [B,q]
    rw [coeff_one_inner_atom,q17_atom_low_coeff]
  have xRead : (((C q*B)*X).coeff k).coeff j.val=
      if 0<k then ((C q*B).coeff (k-1)).coeff j.val else 0 := by
    cases k with
    | zero=>simp only [coeff_mul_X_zero,coeff_zero,Nat.lt_irrefl,ite_false]
    | succ k=>simp only [coeff_mul_X,Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel]
  have cRead : (((C q*B)*C (C (u+c))).coeff k).coeff j.val=
      ((C q*B).coeff k).coeff j.val*(u+c) := by rw [coeff_mul_C,coeff_mul_C]
  rw [q17_shift_form]
  change ((C p*B+(C q*B)*(X+C (C (u+c)))).coeff k).coeff j.val=_
  rw [mul_add]
  simp only [coeff_add,xRead,cRead,hp,hq]
  ring

variable {K : Type*} [Field K]

/-- Exact same q18 as the previously audited constant term, now
reading any of its first four diagonal coefficients. -/
theorem canonical_q18_shift_low_coeff (u c : K) (j : Fin 4) (k : ℕ) :
    ((canonicalQ18QuadShift u c).coeff k).coeff j.val=
      q18OriginalHead K j*(u^18*(c^(18-k)*(Nat.choose 18 k:K))) := by
  unfold canonicalQ18QuadShift
  rw [q18_atom]
  simp only [tensorValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,
    ←IntegerPolyRootReplay.Kronecker.map_horner (C:K[X]→+*(K[X])[X])]
  rw [mul_comm ((C (C u)*(X+C (C c)))^18),coeff_one_inner_atom,q18_atom_low_coeff]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
