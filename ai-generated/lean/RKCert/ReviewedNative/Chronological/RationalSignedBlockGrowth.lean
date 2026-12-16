module

public import RKCert.ReviewedNative.Chronological.RationalBlockGrowth
public import RKCert.ReviewedNative.Chronological.RationalInfinityResidue
import Lean.Elab.Tactic.Omega

public section

/-! # The full affine block gap at signed grades -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K ι κ η : Type*} [Field K] [Fintype ι] [Fintype κ] [Fintype η]

private theorem power_degree (d : ℤ) :
    ((RatFunc.X : RatFunc K)^d).intDegree=d := by
  have nat (n : ℕ) : ((RatFunc.X : RatFunc K)^n).intDegree=(n:ℤ) := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero]; exact RatFunc.intDegree_one
    | succ n ih =>
      rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero n RatFunc.X_ne_zero)
        RatFunc.X_ne_zero,ih,RatFunc.intDegree_X,Int.natCast_succ]
  cases d with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using nat n
  | negSucc n =>
    have cast : ((n+1:ℕ):ℤ)=(n:ℤ)+1 := by simp only [Nat.cast_add,Nat.cast_one]
    rw [Int.negSucc_eq,← cast,zpow_neg,zpow_natCast,RatFunc.intDegree_inv,nat]

/-- The full-block +2 result applies also to a signed attained
head grade. The output is *nonzero*; degree zero assigned to the
zero function cannot stand in for attainment at negative grades. -/
theorem affineBlock_grows_two_signed
    (T D : Matrix η ι K) (C B : Matrix κ κ K) (E A : Matrix κ ι K)
    (nil : B*B=0) (comm : B*C=C*B)
    (detect : Disjoint D.mulVecLin.ker (B*A).mulVecLin.ker)
    (a : K) (u : ι → RatFunc K) (v : κ → RatFunc K)
    (head : u∈rationalPencilKernel T D a)
    (block : rationalRead C v-(RatFunc.X : RatFunc K) • rationalRead B v =
      rationalRead E u+(RatFunc.X : RatFunc K) • rationalRead A u)
    (d : ℤ) (bound : ∀ i, u i=0 ∨ (u i).intDegree≤d)
    (peak : ∃ i, u i≠0 ∧ (u i).intDegree=d) :
    ∃ j, rationalRead C v j≠0 ∧ d+1<(rationalRead C v j).intDegree := by
  let s : RatFunc K := (RatFunc.X : RatFunc K)^(-d)
  let u' := s • u
  let v' := s • v
  have s0 : s≠0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have ds : s.intDegree= -d := power_degree _
  have reg (i : ι) : (u' i).intDegree≤0 := by
    change (s*u i).intDegree≤0
    by_cases zero : u i=0
    · rw [zero,mul_zero,RatFunc.intDegree_zero]
    · rw [RatFunc.intDegree_mul s0 zero,ds]
      have h := (bound i).resolve_left zero
      omega
  obtain ⟨i,nz,hi⟩ := peak
  have top : u' i≠0 ∧ (u' i).intDegree=0 := by
    change s*u i≠0 ∧ (s*u i).intDegree=0
    exact ⟨mul_ne_zero s0 nz,by rw [RatFunc.intDegree_mul s0 nz,ds,hi,neg_add_cancel]⟩
  have head' : u'∈rationalPencilKernel T D a := Submodule.smul_mem _ _ head
  have block' : rationalRead C v'-(RatFunc.X : RatFunc K) • rationalRead B v' =
      rationalRead E u'+(RatFunc.X : RatFunc K) • rationalRead A u' := by
    simpa only [u',v',LinearMap.map_smul,smul_add,smul_sub,smul_comm (RatFunc.X : RatFunc K) s] using
      congrArg (fun x : κ → RatFunc K => s • x) block
  obtain ⟨j, hj⟩ := affineBlock_grows_two T D C B E A nil comm detect a u' v' head' block'
    0 le_rfl reg ⟨i,top⟩
  change 0+1<(rationalRead C (s • v) j).intDegree at hj
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at hj
  have z : rationalRead C v j≠0 := by
    intro h
    rw [h,mul_zero,RatFunc.intDegree_zero] at hj
    omega
  rw [RatFunc.intDegree_mul s0 z,ds] at hj
  exact ⟨j,z,by omega⟩

end RKResearch.Certified.Graded.Chronological
