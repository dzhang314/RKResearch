module
public import SDIRKSevenSparseDetProgram
public import SDIRKSevenVisibleGhostTapeSound
public import SDIRKSevenCoefficientResultant

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open scoped Matrix
open RKResearch.Certified.CoefficientResultant

section Read
variable {A K : Type*} [Arithmetic A] [CommRing K]
local instance : Arithmetic K := ringArith K
variable (f : ProgramMap A K) (zero : A→Bool) (sound : ∀ a,zero a=true→f.f a=0)

private theorem sum_read (a : List A) : f.f (ghostSum a)=(a.map f.f).sum := by
  induction a with
  | nil => simp [ghostSum,ProgramMap.num,native_num]
  | cons c a ih =>
    change f.f (c+ghostSum a)=f.f c+(a.map f.f).sum
    rw [f.add,ih]

include sound in
theorem sparseTapeDet_read (n : Nat) (M : Fin n→Fin n→A) :
    f.f (sparseTapeDet zero n M) = (Matrix.of (fun i j=>f.f (M i j))).det := by
  induction n with
  | zero => simp [sparseTapeDet,ProgramMap.num,native_num]
  | succ n ih =>
    rw [sparseTapeDet,sum_read f,Matrix.det_succ_row_zero]
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Matrix.of_apply]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    split
    · rename_i e
      rw [ProgramMap.num,native_num,sound _ e,mul_zero,zero_mul,Nat.cast_zero]
    · rw [ProgramMap.mul,ProgramMap.mul,ProgramMap.power,ProgramMap.neg,ProgramMap.num,
        native_num,native_pow,Nat.cast_one,ih]
      rfl

private theorem tapeCoeffShift_read {d : Nat} (a : Fin (d+1)→A) (s j : Nat) :
    f.f (tapeCoeffShift a s j)=shiftedCoeff (fun i=>f.f (a i)) s j := by
  unfold tapeCoeffShift shiftedCoeff
  split <;> simp_all [ProgramMap.num,native_num]

include sound in
theorem tapeResultant_read {d e : Nat} (a : Fin (d+1)→A) (b : Fin (e+1)→A) :
    f.f (tapeResultant zero a b)=fixedResultant (fun i=>f.f (a i)) (fun i=>f.f (b i)) := by
  unfold tapeResultant fixedResultant
  rw [sparseTapeDet_read f zero sound]
  congr 1
  ext i j
  induction i using Fin.addCases <;>
    simp only [Matrix.of_apply,tapeSylvester,fixedSylvester,Fin.addCases_left,Fin.addCases_right,
      tapeCoeffShift_read]

#print axioms sparseTapeDet_read
#print axioms tapeResultant_read
end Read
end RKResearch.Certified.MixedResidue.AAFour
end
