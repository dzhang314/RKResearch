module
public import ERK12RawProtectedReadBase
public import RKCert.ReviewedNative.RowAnnihilator
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem raw_cyclic_own_head_of_top {s L : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b v : Fin s→K}
    (strict : ∀ i j,i≤j→A i j=0) (size : L+1=s)
    (top : tap A b L v≠0) (j : ℕ) (paid : j ≤ L) :
    η A v j ⟨j,by omega⟩≠0 := by
  intro zero
  have base : LateAt 0 v := fun _ bad=>(Nat.not_lt_zero _ bad).elim
  have late : LateAt j (η A v j) := by
    simpa only [Nat.zero_add] using base.pow strict j
  have grow := late.next (by omega) zero
  have z := grow.tap_zero (b:=b) strict (L-j) (by omega)
  rw [tap_then_pow,show L-j+j=L by omega] at z
  exact top z

omit [CharZero K] in
theorem raw_row_head_only {s j : ℕ} {w v : Fin s→K}
    (room : j < s) (late : LateAt j v) (closed : ∀ i : Fin s, j < (i : ℕ) → w i=0) :
    row w v=w ⟨j,room⟩*v ⟨j,room⟩ := by
  let q : Fin s := ⟨j,room⟩
  rw [row_apply,dotProduct,Finset.sum_eq_single q]
  · intro i _ ne
    by_cases low : i.val < j
    · rw [late i low,mul_zero]
    · have high : j < (i : ℕ) := by
        have different : i.val ≠ j := by
          intro eq
          apply ne
          apply Fin.ext
          exact eq
        omega
      rw [closed i high,zero_mul]
  · simp

abbrev linearNewtonShadow {s : ℕ} (b y h : Fin s→K) (t : K) : Fin s→K :=
  fun i=>h i+t*(y i*b i)

omit [CharZero K] in
private theorem row_linear_shadow {s : ℕ} (b y h v : Fin s→K) (t : K) :
    row (linearNewtonShadow b y h t) v=row h v+t*row (diag y b) v := by
  simp only [linearNewtonShadow,row_apply,dotProduct,diag_apply,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

/-- The top-visible strict triangular path and the paid zero
third/fourth taps give all three late actual ratios simultaneously.
No barycentric derivative or individual earlier b pivot is used. -/
theorem raw_distinct_three_donor_shadow_zero
    {A : Matrix (Fin 6) (Fin 6) K} {b y h v : Fin 6→K}
    (strict : ∀ i j,i≤j→A i j=0)
    (top : tap A b 5 v≠0)
    (three : tap A b 3 v=0) (four : tap A b 4 v=0)
    (ht : h 5=0) (yt : y 5=0)
    (pH : h 4=-(b 4*y 4^2)) (aligned : mat A.transpose b=diag y b)
    (hEarly : ∀ j ≤ 3,row h (η A v j)=0) :
    ∀ i : Fin 6,2 ≤ i.val → linearNewtonShadow b y h (y 4) i=0 := by
  let r := linearNewtonShadow b y h (y 4)
  have r5 : r 5=0 := by simp [r,linearNewtonShadow,ht,yt]
  have r4 : r 4=0 := by
    change h 4+y 4*(y 4*b 4)=0
    rw [pH]
    ring
  have base : LateAt 0 v := fun _ bad=>(Nat.not_lt_zero _ bad).elim
  have beta (j : ℕ) : row (diag y b) (η A v j)=tap A b (j+1) v := by
    rw [←aligned,row_mat_transpose,eta_step]
    rfl
  have rRead (j : ℕ) (paid : j ≤ 3) (zero : tap A b (j+1) v=0) : row r (η A v j)=0 := by
    change row (linearNewtonShadow b y h (y 4)) (η A v j)=0
    rw [row_linear_shadow,hEarly j paid,beta j,zero,mul_zero,zero_add]
  have rHigh (i : Fin 6) (gt : 3 < (i : ℕ)) : r i=0 := by
    have alt : i.val = 4 ∨ i.val = 5 := by have :=i.isLt;omega
    rcases alt with e|e
    · rw [show i=(4:Fin 6) from Fin.ext e]; exact r4
    · rw [show i=(5:Fin 6) from Fin.ext e]; exact r5
  have p₃ := raw_cyclic_own_head_of_top (L:=5) strict (by decide) top 3 (by decide)
  have p₂ := raw_cyclic_own_head_of_top (L:=5) strict (by decide) top 2 (by decide)
  have h3 := rRead 3 (by decide) four
  rw [raw_row_head_only (j:=3) (by decide) (base.pow strict 3) rHigh] at h3
  have r3 : r 3=0 := (mul_eq_zero.mp h3).resolve_right p₃
  have late3 (i : Fin 6) (gt : 2 < (i : ℕ)) : r i=0 := by
    by_cases high : 3 < (i : ℕ)
    · exact rHigh i high
    · have eq : i=(3:Fin 6) := Fin.ext (by change i.val=3;omega)
      rwa [eq]
  have h2 := rRead 2 (by decide) three
  rw [raw_row_head_only (j:=2) (by decide) (base.pow strict 2) late3] at h2
  have r2 : r 2=0 := (mul_eq_zero.mp h2).resolve_right p₂
  intro i low
  by_cases gt : 2 < (i : ℕ)
  · exact late3 i gt
  · have eq : i=(2:Fin 6) := Fin.ext (by change i.val=2;omega)
    rwa [eq]

#print axioms raw_cyclic_own_head_of_top
#print axioms raw_distinct_three_donor_shadow_zero

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
