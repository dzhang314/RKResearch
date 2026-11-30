module
public import ERK12RawDistinctProtectedRatio
public import ERK12OriginalTransposeMaximum
public import RKCert.ReviewedNative.WeightedClockBand
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch Polynomial
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]

theorem raw_three_late_roots_zero {P : K[X]} {a b c : K}
    (degree : P.degree<(3:WithBot ℕ)) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ra : P.eval a=0) (rb : P.eval b=0) (rc : P.eval c=0) :
    P=0 := by
  let S : Finset K := {a,b,c}
  have s : S.card=3 := by
    change (insert a ({b,c}:Finset K)).card=3
    rw [Finset.card_insert_of_notMem (by simp [ab,ac]),Finset.card_pair bc]
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
  · rwa [s]
  · intro z hz
    change z∈({a,b,c}:Finset K) at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption

/-- Three literal silent late donor slots kill the degree-two
correction polynomial in the true retained equation. The clock
and h-active conditions refer to actual physical row reads. -/
theorem raw_retained_linear_shadow_correction_zero
    {A : Matrix (Fin 6) (Fin 6) K} {y h r : Fin 6→K}
    (strict : ∀ i j,i≤j→A i j=0)
    (active : ∀ i : Fin 6,(i : ℕ) < 5 → h i≠0)
    (inj : ∀ i j : Fin 6,(i : ℕ) < 5 → (j : ℕ) < 5 → y i=y j → i=j)
    (silent : ∀ i : Fin 6,2 ≤ i.val → r i=0)
    (P : K[X]) (degree : P.degree<(3:WithBot ℕ))
    (law : (3:K) • mat A.transpose (diag y r)=
      diag y (diag y r)+(fun i=>P.eval (y i)*h i)) :
    P=0 := by
  have root (i : Fin 6) (lo : 2 ≤ i.val) (hi : (i : ℕ) < 5) : P.eval (y i)=0 := by
    have zero : mat A.transpose (diag y r) i=0 :=
      strict_transpose_zero_at_support_ceiling strict (fun j gt=>by
        have le : (i:ℕ)<(j:ℕ) := gt
        rw [diag_apply,silent j (by omega),mul_zero])
    have mark := congrFun law i
    change (3:K)*mat A.transpose (diag y r) i=
      y i*(y i*r i)+P.eval (y i)*h i at mark
    rw [zero,mul_zero,silent i lo,mul_zero,mul_zero,zero_add] at mark
    exact (mul_eq_zero.mp mark.symm).resolve_right (active i hi)
  exact raw_three_late_roots_zero degree
    (fun e=>(by decide : (2:Fin 6)≠3) (inj 2 3 (by decide) (by decide) e))
    (fun e=>(by decide : (2:Fin 6)≠4) (inj 2 4 (by decide) (by decide) e))
    (fun e=>(by decide : (3:Fin 6)≠4) (inj 3 4 (by decide) (by decide) e))
    (root 2 (by decide) (by decide)) (root 3 (by decide) (by decide))
    (root 4 (by decide) (by decide))

/-- Once the same true original correction vanishes, the original
strict transpose cannot support the shadow's Y-weighted part.
Its two literal original moment sums give the contradiction. -/
theorem original_linear_shadow_exclusion {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K}
    (strict : ∀ i j,i≤j→A i j=0)
    (b y h : Fin s→K) (t : K) (tne : t≠0)
    (law : (3:K) • mat A.transpose (diag y (linearNewtonShadow b y h t))=
      diag y (diag y (linearNewtonShadow b y h t)))
    (hMoment : (∑ i,y i*h i)=0) (bMoment : (∑ i,y i^2*b i)≠0) :
    False := by
  let r := linearNewtonShadow b y h t
  have zero : diag y r=0 :=
    strict_transpose_diagonal_supported_zero strict 3 y (diag y r)
      (fun i none=>by rw [diag_apply,none,zero_mul]) law
  have sum : (∑ i,y i*h i)+t*(∑ i,y i^2*b i)=∑ i,(diag y r) i := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change y i*h i+t*(y i^2*b i)=y i*(h i+t*(y i*b i))
    ring
  rw [zero,hMoment,zero_add] at sum
  have rest : t*(∑ i,y i^2*b i)=0 := by simpa using sum
  exact bMoment ((mul_eq_zero.mp rest).resolve_left tne)

#print axioms raw_three_late_roots_zero
#print axioms raw_retained_linear_shadow_correction_zero
#print axioms original_linear_shadow_exclusion

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
