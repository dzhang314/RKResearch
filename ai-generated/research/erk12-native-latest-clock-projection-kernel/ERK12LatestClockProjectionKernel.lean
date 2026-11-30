module
public import ERK12LatestClockProjection
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

theorem maskedClockCharge_zero_when_no_active {S : Finset (Fin s)} {c h : Fin s→K}
    {a : K} (none : latestClockRep S c h a=none) (v : Fin s→K) :
    clockCharge (maskH S h) c v a=0 := by
  classical
  rw [clockCharge,row_apply,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases inS : i∈S
  · by_cases atA : c i=a
    · have zero : h i=0 := by
        by_contra live
        exact latestClockRep_none_excludes_active none (mem_localActiveFibre.mpr ⟨inS,atA,live⟩)
      simp [maskH,inS,zero]
    · simp [clockPart,atA]
  · simp [maskH,inS]

/-- Every original raw pool survives with its exact signed mass.
The normalization is one genuinely nonzero selected h-entry. -/
theorem latestClockProjection_preserves_masked_pools (S : Finset (Fin s)) (c h v : Fin s→K) (a : K) :
    clockCharge (maskH S h) c (latestClockProjection S c h v) a=
      clockCharge (maskH S h) c v a := by
  classical
  cases rep : latestClockRep S c h a with
  | none =>
    rw [maskedClockCharge_zero_when_no_active rep,
      maskedClockCharge_zero_when_no_active rep]
  | some i =>
    obtain ⟨inS,ci,hi⟩ := mem_localActiveFibre.mp (latestClockRep_member rep)
    have keep : latestClockRep S c h (c i)=some i := by rwa [ci]
    let w := latestClockProjection S c h v
    have pool : clockCharge (maskH S h) c w a=maskH S h i*clockPart c a w i := by
      rw [clockCharge,row_apply,dotProduct,Finset.sum_eq_single i]
      · intro j _ diff
        by_cases jS : j∈S
        · by_cases cj : c j=a
          · have no : latestClockRep S c h a≠some j := by
              intro other
              rw [rep] at other
              exact diff (Option.some.inj other).symm
            simp [w,clockPart,cj,latestClockProjection_at,jS,no]
          · simp [clockPart,cj]
        · simp [maskH,jS]
      · simp
    change clockCharge (maskH S h) c w a=_
    rw [pool,maskH,ite_eq_left inS,clockPart,ite_eq_left ci]
    change h i*latestClockProjection S c h v i=_
    rw [latestClockProjection_at,ite_eq_left inS,ite_eq_left keep,ci,
      ←mul_assoc,mul_inv_cancel₀ hi,one_mul]

theorem clockCharge_mask_of_support (S : Finset (Fin s)) (h c v : Fin s→K)
    (outside : ∀ i∉S,v i=0) (a : K) :
    clockCharge (maskH S h) c v a=clockCharge h c v a := by
  classical
  simp only [clockCharge,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases inS : i∈S
  · simp [maskH,inS]
  · simp [maskH,inS,clockPart,outside i inS]

private theorem clockCharge_difference (h c v w : Fin s→K) (a : K) :
    clockCharge h c (v-w) a=clockCharge h c v a-clockCharge h c w a := by
  classical
  simp only [clockCharge,row_apply,dotProduct,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ci : c i=a <;> simp [clockPart,ci,mul_sub]

theorem latestClockProjection_preserves_full_pools (S : Finset (Fin s)) (c h v : Fin s→K) (a : K) :
    clockCharge h c (latestClockProjection S c h v) a=clockCharge h c v a := by
  let w := latestClockProjection S c h v
  have outside (i : Fin s) (off : i∉S) : (w-v) i=0 := by
    simp [w,latestClockProjection_at,off]
  have z : clockCharge (maskH S h) c (w-v) a=0 := by
    rw [clockCharge_difference,show w=latestClockProjection S c h v from rfl,
      latestClockProjection_preserves_masked_pools,sub_self]
  rw [clockCharge_mask_of_support S h c (w-v) outside,clockCharge_difference,sub_eq_zero] at z
  exact z

/-- Kernel is exactly the coordinate-supported separate local-pool
kernel. Neither early physical coordinates nor raw silent rows
are accidentally retained in its image. -/
theorem latestClockProjection_zero_iff (S : Finset (Fin s)) (c h v : Fin s→K) :
    latestClockProjection S c h v=0 ↔
      (∀ i∉S,v i=0) ∧ ∀ a,clockCharge h c v a=0 := by
  constructor
  · intro e
    constructor
    · intro i off
      have z := congrFun e i
      simpa [latestClockProjection_at,off] using z
    · intro a
      have z := latestClockProjection_preserves_full_pools S c h v a
      rw [e] at z
      simpa [clockCharge,clockPart,row_apply,dotProduct] using z.symm
  · rintro ⟨out,zero⟩
    ext i
    have masked (a : K) : clockCharge (maskH S h) c v a=0 :=
      (clockCharge_mask_of_support S h c v out a).trans (zero a)
    by_cases inS : i∈S
    · simp [latestClockProjection_at,inS,masked]
    · simp [latestClockProjection_at,inS,out i inS]

theorem latestClockProjection_idempotent (S : Finset (Fin s)) (c h v : Fin s→K) :
    latestClockProjection S c h (latestClockProjection S c h v)=latestClockProjection S c h v := by
  ext i
  by_cases inS : i∈S
  · simp [latestClockProjection_at,inS,latestClockProjection_preserves_masked_pools]
  · simp [latestClockProjection_at,inS]

private theorem clockCharge_clock_diagonal (h c v : Fin s→K) (a : K) :
    clockCharge h c (diag c v) a=a*clockCharge h c v a := by
  classical
  simp only [clockCharge,row_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ci : c i=a
  · simp [clockPart,ci,diag_apply,mul_left_comm]
  · simp [clockPart,ci]

theorem latestClockProjection_commutes_clock (S : Finset (Fin s)) (c h v : Fin s→K) :
    latestClockProjection S c h (diag c v)=diag c (latestClockProjection S c h v) := by
  ext i
  by_cases inS : i∈S
  · by_cases rep : latestClockRep S c h (c i)=some i
    · rw [latestClockProjection_at S c h (diag c v) i,ite_eq_left inS,ite_eq_left rep,
        clockCharge_clock_diagonal,diag_apply,latestClockProjection_at S c h v i,
        ite_eq_left inS,ite_eq_left rep,mul_left_comm]
    · simp [latestClockProjection_at,inS,rep,diag_apply]
  · simp [latestClockProjection_at,inS,diag_apply]

#print axioms latestClockProjection_preserves_masked_pools
#print axioms latestClockProjection_preserves_full_pools
#print axioms latestClockProjection_zero_iff
#print axioms latestClockProjection_idempotent
#print axioms latestClockProjection_commutes_clock

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
