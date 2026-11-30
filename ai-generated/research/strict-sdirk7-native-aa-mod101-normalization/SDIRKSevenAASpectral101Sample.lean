module
public import SDIRKSevenAASpectral101SampleProgram
public import SDIRKSevenAASpectral101Quotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.Certified.CoefficientResultant
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
local instance : Arithmetic Mod101 := ringArith Mod101
local instance : Arithmetic Nat := mod101Scalar

abbrev sample101 : Mod101 := (spectral101Sample:Mod101)

theorem spectral101SampleColumn_read (rows : List (List Int)) (j : Nat) :
    (spectral101SampleColumn rows j:Mod101)=(bar101 (readZColumn rows j)).eval sample101 := by
  let g := mod101ScalarMap (RingHom.id Mod101)
  have h := @ProgramMap.horner_map Nat Mod101 mod101Scalar (ringArith Mod101) g spectral101Sample (jetColumn rows j)
  have x : g.f spectral101Sample=sample101 := rfl
  have hn : g.f (@horner Nat mod101Scalar spectral101Sample (jetColumn rows j))=
      (spectral101SampleColumn rows j:Mod101) := rfl
  rw [x,hn] at h
  rw [h,eval_map,readZColumn,polyList_eval]
  exact ure_horner _ _ |>.symm

theorem spectral101SampleF_read (i : Fin 31) :
    (((spectral101SampleF[i.val]?).getD 0:Nat):Mod101)=(bar101 (primaryInZ i)).eval sample101 := by
  have h : (spectral101SampleF[i.val]?).getD 0=spectral101SampleColumn primaryFCoeffs i.val := by
    rw [spectral101SampleF,List.getElem?_toArray,List.getElem?_ofFn,dite_eq_left i.isLt]
    rfl
  rw [h]
  exact spectral101SampleColumn_read _ _

theorem spectral101SampleH_read (i : Fin 93) :
    (((spectral101SampleH[i.val]?).getD 0:Nat):Mod101)=(bar101 (secondaryInZ i)).eval sample101 := by
  have h : (spectral101SampleH[i.val]?).getD 0=spectral101SampleColumn secondaryHCoeffs i.val := by
    rw [spectral101SampleH,List.getElem?_toArray,List.getElem?_ofFn,dite_eq_left i.isLt]
    rfl
  rw [h]
  exact spectral101SampleColumn_read _ _

def sampleSylvester : Matrix (Fin 122) (Fin 122) Mod101 :=
  fixedSylvester (fun i=>(bar101 (primaryInZ i)).eval sample101)
    (fun i=>(bar101 (secondaryInZ i)).eval sample101)

def sampleInverse : Matrix (Fin 122) (Fin 122) Mod101 :=
  fun i j=>(spectral101SampleInvEntry spectral101SampleInverse i j:Mod101)

theorem sample101_entry_read (i j : Fin (30+92)) :
    (spectral101SampleAt spectral101SampleF spectral101SampleH i j:Mod101)=sampleSylvester i j := by
  change _=fixedSylvester (fun i=>(bar101 (primaryInZ i)).eval sample101)
    (fun i=>(bar101 (secondaryInZ i)).eval sample101) i j
  induction i using Fin.addCases with
  | left i =>
    have k : i.val<30 := i.isLt
    simp only [spectral101SampleAt,Fin.val_castAdd,ite_eq_left k,fixedSylvester,Fin.addCases_left]
    unfold spectral101ShiftAt shiftedCoeff
    split_ifs with s
    · exact spectral101SampleH_read ⟨j.val-i.val,by omega⟩
    · simp
  | right i =>
    have k : ¬30+i.val<30 := by omega
    simp only [spectral101SampleAt,Fin.val_natAdd,ite_eq_right k,Nat.add_sub_cancel_left,
      fixedSylvester,Fin.addCases_right]
    unfold spectral101ShiftAt shiftedCoeff
    split_ifs with s
    · exact spectral101SampleF_read ⟨j.val-i.val,by omega⟩
    · simp

theorem sample101_dot_read (i j : Fin 122) :
    (spectral101SampleDot spectral101SampleF spectral101SampleH spectral101SampleInverse i j:Mod101)=
      (sampleSylvester*sampleInverse) i j := by
  rw [spectral101SampleDot,ZMod.natCast_mod,Nat.cast_list_sum,List.map_ofFn,List.sum_ofFn,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change (((spectral101SampleAt spectral101SampleF spectral101SampleH i k*
    spectral101SampleInvEntry spectral101SampleInverse k j):Nat):Mod101)=_
  rw [Nat.cast_mul,sample101_entry_read]
  rfl

theorem all_square_checks {n : Nat} (test : Fin n→Fin n→Bool)
    (h : (List.ofFn fun i=>(List.ofFn (test i)).all id).all id=true)
    (i j : Fin n) : test i j=true := by
  have a : (List.ofFn (test i)).all id=true :=
    List.all_eq_true.mp h ((List.ofFn (test i)).all id) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact List.all_eq_true.mp a (test i j) (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem sample101_inverse_sound (replay : spectral101SamplePassed=true) : sampleSylvester*sampleInverse=1 := by
  classical
  let c : Fin 122→Fin 122→Nat := spectral101SampleDot spectral101SampleF spectral101SampleH spectral101SampleInverse
  let b : Fin 122→Fin 122→Bool := fun i j=>c i j==(if i=j then 1 else 0)
  have h : (List.ofFn fun i : Fin 122 => (List.ofFn (b i)).all id).all id=true := replay
  ext i j
  have e : c i j=(if i=j then 1 else 0) := beq_iff_eq.mp (all_square_checks b h i j)
  have e' := congrArg (fun a : Nat=>(a:Mod101)) e
  change (spectral101SampleDot spectral101SampleF spectral101SampleH spectral101SampleInverse i j:Mod101)=_ at e'
  rw [sample101_dot_read] at e'
  by_cases k : i=j <;> simpa [Matrix.one_apply,k] using e'

theorem aaJointResultant_mod101_nonzero_of_sample (replay : spectral101SamplePassed=true) :
    bar101 aaJointResultant≠0 := by
  letI : Fact (1 < (101:Nat)) := ⟨by decide⟩
  have z : sampleSylvester.det≠0 := by
    intro d
    have h := congrArg Matrix.det (sample101_inverse_sound replay)
    rw [Matrix.det_mul,Matrix.det_one,d,zero_mul] at h
    exact zero_ne_one h
  have mapEval := fixedResultant_map ((evalRingHom sample101).comp (Polynomial.mapRingHom ZTo101))
    primaryInZ secondaryInZ
  change sampleSylvester.det=(bar101 aaJointResultant).eval sample101 at mapEval
  intro w
  rw [w,eval_zero] at mapEval
  exact z mapEval

#print axioms sample101_inverse_sound
#print axioms aaJointResultant_mod101_nonzero_of_sample

end
end RKResearch.Certified.MixedResidue.AAFour
end
