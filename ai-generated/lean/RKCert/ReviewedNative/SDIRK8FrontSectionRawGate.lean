module

public import RKCert.ReviewedNative.SDIRK8FrontSectionRawCircuit
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker KroneckerSource Legendre

set_option maxRecDepth 2048 in
theorem sextic_check : check 68 (2^160) rawC candidate=true := by decide

variable {R : Type*} [CommRing R]

theorem raw_expansion [Nontrivial R] (u : R) :
    FullFourth.raw (3:R) u u=horner X ((rawList.map (fun z=>IntegerPolyRootReplay.eval z u)).map C) := by
  have e:=of_check (C u) X sextic_check
  simpa only [raw_read,candidate,nestedC_value,List.map_map,Function.comp_def,value,
    ←Kronecker.map_horner Polynomial.C] using e

theorem horner_coeff (l : List R) (i : ℕ) : (horner X (l.map C)).coeff i=l.getD i 0 := by
  induction l generalizing i with
  | nil=>simp [horner,List.getD]
  | cons a l ih=>
    cases i with
    | zero=>simp [horner,List.getD]
    | succ i=>simpa only [List.map_cons,horner,coeff_add,coeff_C,ite_eq_right (Nat.succ_ne_zero i),
        zero_add,coeff_X_mul,List.getD_cons_succ] using ih i

theorem original_sextic_coeff [Nontrivial R] (u : R) (i : Fin 7) :
    (FullFourth.raw (3:R) u u).coeff i=IntegerPolyRootReplay.eval (kcoef i) u := by
  rw [raw_expansion,horner_coeff]
  fin_cases i <;>rfl

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
