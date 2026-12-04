module

public import RKCert.ReviewedNative.SDIRK8FourthCalibratedActual
public import RKCert.ReviewedNative.SDIRK8FourthLocalCubicDegree
public import RKCert.ReviewedNative.SDIRK8SharedRawClockMoments
public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedEven
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open RKResearch Polynomial GradedPathHeight ShiftedWords CubicReads RearRead
open Interpolation DelayedRatio Opening Primitive.Occupied
open scoped Polynomial

variable {K : Type*} [Field K]

/-- The shared cleared cubic in the dimensionless shift. -/
noncomputable def negativeCubic (g u : K) : K[X] :=
  C (coefD false g u 2)*k₀ g u + C (coefP false g u 2)*k₁ g u

theorem negative_cubic_degree (g u : K) : (negativeCubic g u).natDegree≤3 := by
  have h := degrees g u
  unfold negativeCubic
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans h.1) ((natDegree_C_mul_le _ _).trans h.2))

/-- The two symmetric word moments paired with the threefold trace
of the actual shared cubic. No sum/product divisor is taken. -/
noncomputable def negativeTrace (g u : K) : K :=
  let q := negativeCubic g u
  let J := sharedClockJ g u
  let S := sharedClockS g u-2*J
  let T := sharedClockT g u-sharedClockS g u+J
  2*q.coeff 0*J^3+q.coeff 1*S*J^2+
    q.coeff 2*(S^2-2*T*J)*J+q.coeff 3*(S^3-3*S*T*J)

variable [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem negative_physical_trace_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (f : Fit F) (negative : f.lam=-1) : negativeTrace g (F.t/g)=0 := by
  let u := F.t/g
  let x := shift A g (F.spine.node 3)/g
  let y := rearShift A g (F.spine.node 6)/g
  have hx : x=nodes A (F.spine.node 3)/g-1 := by
    change (nodes A (F.spine.node 3)-g*1)/g=nodes A (F.spine.node 3)/g-1
    field_simp
  have hy : y=(1-nodes A (F.spine.node 6))/g-1 := by
    change (1-g-nodes A (F.spine.node 6))/g=(1-nodes A (F.spine.node 6))/g-1
    field_simp
    ring
  obtain ⟨a,b⟩ := actual_shared_deflated_cubics F o lo ng hd dirty shared f
  have bb : f.lam^2=1 := by rw [negative];norm_num
  rw [bb,one_mul] at b
  have d : coefP false g u 2=f.co*coefD false g u 2 :=
    (negative_even_and_p2 F o lo ng hd dirty shared f negative).2
  let q := negativeCubic g u
  have ex : q.eval x=0 := by
    simp only [q,negativeCubic,eval_add,eval_mul,eval_C,d]
    linear_combination coefD false g u 2*a
  have ey : q.eval y=0 := by
    simp only [q,negativeCubic,eval_add,eval_mul,eval_C,d]
    linear_combination coefD false g u 2*b
  have expand (t : K) : q.eval t=q.coeff 0+q.coeff 1*t+q.coeff 2*t^2+q.coeff 3*t^3 := by
    rw [eval_eq_sum_range' (n:=4) ((negative_cubic_degree g u).trans_lt (by decide)) t]
    simp only [q,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
  rw [expand] at ex ey
  obtain ⟨sum,prod⟩ := actual_shared_clock_moments F o lo ng hd shared
  let J := sharedClockJ g u
  let S := sharedClockS g u
  let T := sharedClockT g u
  have sx : J*(x+y)=S-2*J := by
    rw [hx,hy]
    linear_combination sum
  have tx : J*(x*y)=T-S+J := by
    rw [hx,hy]
    linear_combination prod-sum
  exact paired_cubic_trace sx tx ex ey

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
