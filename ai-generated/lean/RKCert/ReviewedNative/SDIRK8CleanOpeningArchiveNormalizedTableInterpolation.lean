module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableGroup03
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableGroup46
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableGroup789
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTablePointTen
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! Exact read of all twelve literal normalized entries at
U=559,V=2, using the one eleven-point grid. The actual tables
at 7,8,9,10 are reused; only their new Horner sides are checked
here. No determinant or cofactor is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
open Polynomial

abbrev PointField := ZMod 1031

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

theorem candidate_record_789 :
    List.ofFn (fun i : Fin 3=>candidateTable (point789Arg i))=point789Data := by
  decide

theorem candidate_record_ten : candidateTable (10:PointField)=pointTenData := by
  decide

private theorem point_789_matches_candidate (i : Fin 3) :
    normalizedTable (point789Arg i) 559 2=candidateTable (point789Arg i) :=
  congrFun (List.ofFn_injective (normalized_group_789.trans candidate_record_789.symm)) i

def fullGrid (i : Fin 11) : PointField := (i.val:PointField)

theorem full_grid_injective : Function.Injective fullGrid := by
  intro i j e
  have hi : i.val<1031 := lt_trans i.isLt (by decide)
  have hj : j.val<1031 := lt_trans j.isLt (by decide)
  have h:=congrArg ZMod.val e
  change (i.val:PointField).val=(j.val:PointField).val at h
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at h
  exact Fin.ext h

theorem normalized_table_on_grid (i : Fin 11) :
    normalizedTable (fullGrid i) 559 2=candidateTable (fullGrid i) := by
  have hi := i.isLt
  by_cases h4 : i.val<4
  · exact normalized_table_point_03_candidate ⟨i.val,h4⟩
  · by_cases h7 : i.val<7
    · let j : Fin 3 := ⟨i.val-4,by omega⟩
      have e : group46Arg j=fullGrid i := by
        change ((4+(i.val-4):ℕ):PointField)=(i.val:PointField)
        rw [show 4+(i.val-4)=i.val by omega]
      simpa only [e] using normalized_table_point_46_candidate j
    · by_cases h10 : i.val<10
      · let j : Fin 3 := ⟨i.val-7,by omega⟩
        have e : point789Arg j=fullGrid i := by
          change ((7+(i.val-7):ℕ):PointField)=(i.val:PointField)
          rw [show 7+(i.val-7)=i.val by omega]
        simpa only [e] using point_789_matches_candidate j
      · have e : fullGrid i=(10:PointField) := by
          change (i.val:PointField)=(10:PointField)
          rw [show i.val=10 by omega,Nat.cast_ofNat]
        rw [e]
        exact normalized_point_ten.trans candidate_record_ten.symm

private theorem entry_on_grid (p : Fin 11) (i : Fin 4) (j : Fin 3) :
    normalizedEntry (fullGrid p) 559 2 i j=candidateEntry (fullGrid p) i j := by
  rw [←normalized_table_lookup,←candidate_table_lookup,normalized_table_on_grid p]

noncomputable def normalizedPolynomial (i : Fin 4) (j : Fin 3) : PointField[X] :=
  normalizedEntry X (C (559:PointField)) (C (2:PointField)) i j

noncomputable def candidatePolynomial (i : Fin 4) (j : Fin 3) : PointField[X] :=
  candidateEntry (X:PointField[X]) i j

private theorem horner_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (a : IntegerPolyRootReplay.ZP) (x : R) :
    f (IntegerPolyRootReplay.eval a x)=IntegerPolyRootReplay.eval a (f x) := by
  induction a with
  | nil=>exact map_zero f
  | cons r t ih=>simp only [IntegerPolyRootReplay.eval,map_add,map_mul,map_intCast,ih]

private theorem normalized_polynomial_eval (x : PointField) (i : Fin 4) (j : Fin 3) :
    (normalizedPolynomial i j).eval x=normalizedEntry x 559 2 i j := by
  simpa only [normalizedPolynomial,coe_evalRingHom,eval_X,eval_C] using
    normalized_entry_map (evalRingHom x) X (C (559:PointField)) (C (2:PointField)) i j

private theorem candidate_polynomial_eval (x : PointField) (i : Fin 4) (j : Fin 3) :
    (candidatePolynomial i j).eval x=candidateEntry x i j := by
  simpa only [candidatePolynomial,candidateEntry,coe_evalRingHom,eval_X] using
    horner_map (evalRingHom x) (candidateCoeffs i j) (X:PointField[X])

theorem normalized_polynomial_eq_candidate (i : Fin 4) (j : Fin 3) :
    normalizedPolynomial i j=candidatePolynomial i j := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ full_grid_injective
  · intro p
    rw [normalized_polynomial_eval,candidate_polynomial_eval]
    exact entry_on_grid p i j
  · rw [Fintype.card_fin]
    have h : (normalizedPolynomial i j).natDegree≤10 :=
      normalized_entry_degree (559:PointField) (2:PointField) i j
    have c : (candidatePolynomial i j).natDegree≤10 := by
      have b := horner_degree_le_length_sub_one (R:=PointField) (candidateCoeffs i j)
      have l := candidate_length i j
      exact b.trans (by omega)
    exact max_lt_iff.mpr ⟨Nat.lt_succ_of_le h,Nat.lt_succ_of_le c⟩

/-- Read any of the twelve exact normalized entries through an
arbitrary supplied F₁₀₃₁ coefficient map. No quotient need be
reduced or a domain, and no evaluated guard is cancelled. -/
theorem normalized_entry_read {S : Type*} [CommRing S] (f : PointField→+*S)
    (g : S) (i : Fin 4) (j : Fin 3) :
    normalizedEntry g (559:S) (2:S) i j=candidateEntry g i j := by
  let e:=eval₂RingHom f g
  have ex : e (X:PointField[X])=g := eval₂_X _ _
  have eu : e (C (559:PointField))=(559:S) := by
    change (C (559:PointField)).eval₂ f g=_
    rw [eval₂_C,map_ofNat]
  have ev : e (C (2:PointField))=(2:S) := by
    change (C (2:PointField)).eval₂ f g=_
    rw [eval₂_C,map_ofNat]
  have h:=congrArg e (normalized_polynomial_eq_candidate i j)
  change e (normalizedEntry X (C (559:PointField)) (C (2:PointField)) i j)=
    e (IntegerPolyRootReplay.eval (candidateCoeffs i j) (X:PointField[X])) at h
  rw [normalized_entry_map,horner_map,ex,eu,ev] at h
  exact h

theorem normalized_table_read {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) :
    normalizedTable g (559:S) (2:S)=candidateTable g := by
  unfold normalizedTable candidateTable
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact normalized_entry_read f g i j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
