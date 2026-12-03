module

public import RKCert.ReviewedNative.GradedOrientedWordPair
public import RKCert.ReviewedNative.GradedMarkedHeadPencils
import Mathlib.Tactic.FinCases

@[expose] public section

/-! A fixed basis for each of the original three-row or three-column
grade signatures. These are literal word identities for arbitrary
vectors, before using any order, rank, visibility or clock hypothesis. -/
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.Words GradedPathHeight.CubicPencil
open ShiftedWords ShiftedProbes RearRead
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}

def signature (g e f : K) : Fin 3→List (Letter K) :=
  triple [.hop g,.hop g,.hop g] [.hop g,.mark e,.hop g] [.hop g,.mark e,.mark f]
def tail (g : K) : Fin 3→List (Letter K) :=
  triple [.hop g] [.hop g,.hop g] [.hop g,.mark 0]

omit [Field K] in
theorem signature_size (g e f : K) (i : Fin 3) : (signature g e f i).length=3 := by
  fin_cases i <;> rfl
theorem tail_size (g : K) (j : Fin 3) : (tail g j).length≤2 := by
  fin_cases j
  · exact Nat.le_succ 1
  · exact Nat.le_refl 2
  · exact Nat.le_refl 2

theorem signature_col (A : Matrix (Fin s) (Fin s) K) (g : K) (z : Fin s→K) (i j : Fin s) (k : Fin 3) :
    cols (edgeMatrix A g) (nodes A) z i j k=
      run A (signature g (nodes A i) (nodes A j) k) z := by
  let N:=edgeMatrix A g
  fin_cases k
  · change N^3 *ᵥ z=act A (.hop g) (act A (.hop g) (act A (.hop g) z))
    rw [act_hop,act_hop,act_hop,fw_fw,fw_fw]
    rfl
  · change N *ᵥ (fun m=>(nodes A m-nodes A i)*(N *ᵥ z) m)=act A (.hop g) (act A (.mark (nodes A i)) (act A (.hop g) z))
    simp only [act_hop,act_mark,fw,pow_one,N]
    rfl
  · change _=act A (.mark (nodes A j)) (act A (.mark (nodes A i)) (act A (.hop g) z))
    simp only [act_mark,act_hop,fw,pow_one]
    rfl

theorem tail_col (A : Matrix (Fin s) (Fin s) K) (g : K) (z : Fin s→K) (k : Fin 3) :
    after (edgeMatrix A g) (nodes A) z k=run A (tail g k) z := by
  let N:=edgeMatrix A g
  fin_cases k
  · change N *ᵥ z=act A (.hop g) z
    rw [act_hop]
    simp [fw,N]
  · change N^2 *ᵥ z=act A (.hop g) (act A (.hop g) z)
    rw [act_hop,act_hop,fw_fw]
    rfl
  · change (fun i=>nodes A i*(N *ᵥ z) i)=act A (.mark 0) (act A (.hop g) z)
    simp only [act_mark,act_hop,fw,pow_one]
    funext i
    change nodes A i*(N *ᵥ z) i=(nodes A i-0)*(N *ᵥ z) i
    rw [sub_zero]

theorem reflected_mark (A : Matrix (Fin s) (Fin s) K) (a : K) (r : Fin s→K) :
    reverseMark A a r=(fun i=>r i*((1-nodes A i)-a)) := by
  funext i
  rw [mark_at]
  ring

theorem signature_row (A : Matrix (Fin s) (Fin s) K) (g : K) (r : Fin s→K) (i j : Fin s) (k : Fin 3) :
    rows (edgeMatrix A g) (fun n=>1-nodes A n) r i j k=
      backward A (signature g (1-nodes A i) (1-nodes A j) k) r := by
  let N:=edgeMatrix A g
  fin_cases k
  · change r ᵥ* N^3=reverseStep A g (reverseStep A g (reverseStep A g r))
    rw [←row_one_is_step,←row_one_is_step,←row_one_is_step,bw_bw,bw_bw]
    rfl
  · change _=reverseStep A g (reverseMark A (1-nodes A i) (reverseStep A g r))
    simp only [←row_one_is_step,reflected_mark,bw,pow_one]
    rfl
  · change _=reverseMark A (1-nodes A j) (reverseMark A (1-nodes A i) (reverseStep A g r))
    simp only [reflected_mark,←row_one_is_step,bw,pow_one]
    rfl

theorem tail_row (A : Matrix (Fin s) (Fin s) K) (g : K) (r : Fin s→K) (k : Fin 3) :
    before (edgeMatrix A g) (fun i=>1-nodes A i) r k=backward A (tail g k) r := by
  let N:=edgeMatrix A g
  fin_cases k
  · change r ᵥ* N=reverseStep A g r
    rw [←row_one_is_step]
    simp [bw,N]
  · change r ᵥ* N^2=reverseStep A g (reverseStep A g r)
    rw [←row_one_is_step,←row_one_is_step,bw_bw]
    rfl
  · change (fun i=>(r ᵥ* N) i*(1-nodes A i))=reverseMark A 0 (reverseStep A g r)
    simp only [reflected_mark,sub_zero,←row_one_is_step,bw,pow_one,N]

end RKResearch.Certified.Graded.OrientedPencil
