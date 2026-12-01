module
public import ERK12QZeroPrimitiveCalibration
public import ERK12QZeroCubicSamples
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open scoped BigOperators
noncomputable section

theorem eval5_add_scale (P Q : Nat→ℝ) (u v x : ℝ) :
    eval5 realOps (fun j=>u*P j+v*Q j) x=
      u*eval5 realOps P x+v*eval5 realOps Q x := by
  simp only [eval5,real_sum_range]
  simp only [realOps,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem primitiveX5_add_scale (P Q : Nat→ℝ) (u v x : ℝ) :
    primitiveX5 realOps (fun j=>u*P j+v*Q j) x=
      u*primitiveX5 realOps P x+v*primitiveX5 realOps Q x := by
  simp only [primitiveX5,real_sum_range]
  simp only [realOps,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sample_read_early_explicit (a : ℝ) (K : Nat→Nat→ℝ) (u v x : ℝ) (col : Nat) :
    sampleRead realOps true a K u v x col=
      u*primitiveX5 realOps (K col) x-v*(420*(x*((x-a)*eval5 realOps (K col) x))) := by
  simp [sampleRead,sub,realOps,sub_eq_add_neg]

/-- Both exact 3×3 test matrices are genuinely homogeneous
pencils in their two sampling coordinates. -/
theorem sample_read_linear (early : Bool) (a : ℝ) (K : Nat→Nat→ℝ)
    (u v x : ℝ) (col : Nat) :
    sampleRead realOps early a K u v x col=
      u*sampleRead realOps early a K 1 0 x col+v*sampleRead realOps early a K 0 1 x col := by
  cases early with
  | true =>
    simp only [sample_read_early_explicit]
    ring
  | false =>
    let P (u v : ℝ) : Nat→ℝ := fun j=>u*K 0 j+v*K 1 j
    let lo (u v : ℝ) : ℝ := (x-a)*eval5 realOps (P u v) x
    let R (u v : ℝ) : ℝ := if col=0 then primitiveX5 realOps (P u v) x else
      if col=1 then lo u v else x*lo u v
    change R u v=u*R 1 0+v*R 0 1
    have p10 : P 1 0=K 0 := by funext j; simp [P]
    have p01 : P 0 1=K 1 := by funext j; simp [P]
    have lo_mix : lo u v=u*lo 1 0+v*lo 0 1 := by
      simp only [lo,p10,p01]
      rw [show eval5 realOps (P u v) x=
          u*eval5 realOps (K 0) x+v*eval5 realOps (K 1) x from eval5_add_scale (K 0) (K 1) u v x]
      ring
    by_cases h0 : col=0
    · simp only [R,ite_eq_left h0,p10,p01]
      exact primitiveX5_add_scale (K 0) (K 1) u v x
    by_cases h1 : col=1
    · simpa only [R,ite_eq_right h0,ite_eq_left h1] using lo_mix
    · simp only [R,ite_eq_right h0,ite_eq_right h1,lo_mix]
      ring

def trueSample (early : Bool) (Z : Nat→ℝ) (a : Nat) (K : Nat→Nat→ℝ)
    (u v : ℝ) (row : Nat) : ℝ :=
  det3 realOps (fun i j=>sampleRead realOps early (Z a) K u v
    (Z (skip a (skip row i))) j)

/-- The exact portable four-column receipt excludes any nonzero
homogeneous coordinates of a common zero of the actual test matrices. -/
theorem square_test_only_zero (early : Bool) (Z : Nat→ℝ) (a b : Nat)
    (rank : (rankData realOps early Z a b).2≠0) {u v : ℝ}
    (zero : let m := constantRow realOps early (Z a) (Z b)
      let K := scaledBasis realOps early m (pivotDet realOps early m)
      ∀ i : Fin 4,trueSample early Z a K u v i.val=0) :
    u=0 ∧ v=0 := by
  let m := constantRow realOps early (Z a) (Z b)
  let K := scaledBasis realOps early m (pivotDet realOps early m)
  let A (row i j : Nat) := sampleRead realOps early (Z a) K 1 0 (Z (skip a (skip row i))) j
  let B (row i j : Nat) := sampleRead realOps early (Z a) K 0 1 (Z (skip a (skip row i))) j
  have read (row : Nat) (p q : ℝ) :
      trueSample early Z a K p q row=det3 realOps (blend (A row) (B row) p q) := by
    unfold trueSample
    apply congrArg (det3 realOps)
    funext i j
    exact sample_read_linear early (Z a) K p q _ j
  have rr : det4 realOps
      (fun i j=>det3 realOps (blend (A i) (B i) (sampleU j) (sampleV j)))≠0 := by
    have same : (sampleSquare realOps early Z a K)=
        (fun i j=>det3 realOps (blend (A i) (B i) (sampleU j) (sampleV j))) := by
      funext i j
      exact read i _ _
    rw [←same]
    exact rank
  apply cubic_sampling_nonzero_coordinates A B rr
  intro i
  rw [←read i.val u v]
  exact zero i

#print axioms sample_read_linear
#print axioms square_test_only_zero

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
