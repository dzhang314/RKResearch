module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftFactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! In the exact factorial word matrices, strict and mass are
symmetric, while transpose of the marked clock is mass minus
clock. This is the orientation change for the stock right pair. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open GradedPathHeight.MiddlePencil (rowCross colCross)
open IntegralWord (mass mass_step)
open ArchiveQ0 (rear_slot_read dotFour slotRead)
open ArchiveQ0.FrontSlot (frontForm front_slot_read wordBasis)
open ArchiveQ0.ExteriorPencil (entry Kernels Vectors)

variable {R : Type*} [CommRing R]

private theorem i3_cell_matrix_entry (g u v : R) (w : List (Option R)) (bound : w.length≤1)
    (i j : Fin 3) :
    archiveCells g u v w i j=entry (wordBasis g w) (frontForm g u j) (frontForm g v i) := by
  obtain ⟨h0,h1,h2⟩:=rear_slot_read g u v w bound j
  have hf : slotRead g u w j=(fun l=>dotFour (frontForm g u j) (fun k=>wordBasis g w k l)) :=
    funext (front_slot_read g u w j)
  fin_cases i
  · change archiveCells g u v w (0:Fin 3) j=entry (wordBasis g w) (frontForm g u j) (frontForm g v 0)
    rw [h0,hf] <;> rfl
  · change archiveCells g u v w (1:Fin 3) j=entry (wordBasis g w) (frontForm g u j) (frontForm g v 1)
    rw [h1,hf] <;> rfl
  · change archiveCells g u v w (2:Fin 3) j=entry (wordBasis g w) (frontForm g u j) (frontForm g v 2)
    rw [h2,hf] <;> rfl

private theorem i3_entry_transpose (m : Kernels R) (p q : Vectors R) :
    entry m p q=entry (fun i j=>m j i) q p := by
  simp only [entry,dotFour]
  ring

private theorem i3_entry_sub (m n : Kernels R) (p q : Vectors R) :
    entry (fun i j=>m i j-n i j) p q=entry m p q-entry n p q := by
  simp only [entry,dotFour]
  ring

private theorem i3_mass_transpose :
    (fun i j=>(quadraticR0MassMatrix : Kernels R) j i)=quadraticR0MassMatrix := by
  funext i j
  change (mass (j.val+i.val+1):R)=(mass (i.val+j.val+1):R)
  rw [Nat.add_comm j.val i.val]

private theorem i3_strict_transpose (g : R) :
    (fun i j=>quadraticR0StrictMatrix g j i)=quadraticR0StrictMatrix g := by
  funext i j
  simp only [quadraticR0StrictMatrix,Nat.add_comm j.val i.val]

private theorem i3_clock_transpose :
    (fun i j=>(quadraticR0ClockMatrix : Kernels R) j i)=
      (fun i j=>quadraticR0MassMatrix i j-quadraticR0ClockMatrix i j) := by
  funext i j
  have hi:=i.isLt
  have hj:=j.isLt
  have d : i.val+j.val+1≤7 := by omega
  have k : i.val+j.val+1+1=i.val+j.val+2 := by omega
  have h:=congrArg (fun n : ℕ=>(n:R)) (mass_step d)
  simp only [Nat.cast_mul,k,Nat.cast_add,Nat.cast_ofNat] at h
  simp only [quadraticR0ClockMatrix,quadraticR0MassMatrix,Nat.add_comm j.val i.val,
    Nat.cast_add,Nat.cast_one]
  linear_combination -h

theorem quadratic_I3_middle_cells_transpose (g u v : R) (i j : Fin 3) :
    archiveCells g u v [] i j=archiveCells g v u [] j i ∧
    archiveCells g u v [none] i j=archiveCells g v u [none] j i ∧
    archiveCells g u v [some 0] i j=archiveCells g v u [] j i-archiveCells g v u [some 0] j i := by
  let p:=frontForm g u j
  let q:=frontForm g v i
  have eM : ([]:List (Option R)).length≤1 := by simp
  have eT : ([none]:List (Option R)).length≤1 := by simp
  have eC : ([some 0]:List (Option R)).length≤1 := by simp
  refine ⟨?_,?_,?_⟩
  · rw [i3_cell_matrix_entry g u v [] eM i j,i3_cell_matrix_entry g v u [] eM j i]
    change entry (wordBasis g []) p q=entry (wordBasis g []) q p
    rw [quadratic_r0_mass_word_basis,i3_entry_transpose _ p q,i3_mass_transpose]
  · rw [i3_cell_matrix_entry g u v [none] eT i j,i3_cell_matrix_entry g v u [none] eT j i]
    change entry (wordBasis g [none]) p q=entry (wordBasis g [none]) q p
    rw [quadratic_r0_strict_word_basis,i3_entry_transpose _ p q,i3_strict_transpose]
  · rw [i3_cell_matrix_entry g u v [some 0] eC i j,i3_cell_matrix_entry g v u [] eM j i,
      i3_cell_matrix_entry g v u [some 0] eC j i]
    change entry (wordBasis g [some 0]) p q=entry (wordBasis g []) q p-entry (wordBasis g [some 0]) q p
    rw [quadratic_r0_clock_word_basis,quadratic_r0_mass_word_basis,i3_entry_transpose _ p q,
      i3_clock_transpose,i3_entry_sub]

def quadraticI3SwapCofactors (q : Fin 4→R) : Fin 4→R := ![q 0,q 2,q 1,q 3]

theorem quadratic_I3_right_middle_transpose (g u v : R) (q : Fin 4→R) :
    let p:=archiveCofactorMiddle g v u (quadraticI3SwapCofactors q) true
    archiveCofactorMiddle g u v q false=(⟨p.z-p.x,p.z⟩:Pair R) := by
  let s:=quadraticI3SwapCofactors q
  have q0 : s 0=q 0 := rfl
  have q2 : s 2=q 1 := rfl
  obtain ⟨m0,t0,c0⟩:=quadratic_I3_middle_cells_transpose g u v 0 0
  obtain ⟨m1,t1,c1⟩:=quadratic_I3_middle_cells_transpose g u v 0 1
  obtain ⟨m2,t2,c2⟩:=quadratic_I3_middle_cells_transpose g u v 0 2
  let T:=archiveCofactorTable g u v q [none]
  let M:=archiveCofactorTable g u v q []
  let C:=archiveCofactorTable g u v q [some 0]
  let t:=archiveCofactorTable g v u s [none]
  let m:=archiveCofactorTable g v u s []
  let c:=archiveCofactorTable g v u s [some 0]
  change (⟨colCross T C,colCross T M⟩:Pair R)=⟨rowCross t m-rowCross t c,rowCross t m⟩
  simp only [T,M,C,t,m,c,colCross,rowCross,archiveCofactorTable,archivePairedShift,q0,q2,
    m0,t0,c0,m1,t1,c1,m2,t2,c2]
  congr 1 <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
