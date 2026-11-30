module
public import ERK12OriginalTransposeMaximum
public import RKCert.ReviewedNative.WeightedClockBand
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch Polynomial
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- A genuinely degree-at-most-two polynomial with the three
displayed distinct roots vanishes, including the possible zero
polynomial without a degree exception. -/
theorem degree_lt_three_zero_of_zero_two_nonzero {P : K[X]} {a d : K}
    (degree : P.degree<(3:WithBot ℕ)) (a0 : a≠0) (d0 : d≠0) (ad : a≠d)
    (zero : P.eval 0=0) (first : P.eval a=0) (second : P.eval d=0) : P=0 := by
  classical
  let S : Finset K := {0,a,d}
  have distinct : (0:K)∉({a,d}:Finset K) := by simp [a0.symm,d0.symm]
  have size : S.card=3 := by
    change (insert 0 ({a,d}:Finset K)).card=3
    rw [Finset.card_insert_of_notMem distinct,Finset.card_pair ad]
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
  · rwa [size]
  · intro x hx
    change x∈({0,a,d}:Finset K) at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption

abbrev quadraticShadow (b y h : Fin s→K) : Fin s→K :=
  fun i=>h i+y i^2*b i

/-- Strict reverse propagation excludes the zero affine pivot once
the two true nonzero donor roots of the degree-two correction have
been earned. The third root is earned at the reverse-first actual
nonzero read, not assumed to be a retained or living coordinate. -/
theorem raw_original_affine_zero_impossible
    {A : Matrix (Fin s) (Fin s) K} (strict : ∀ i j,i≤j→A i j=0)
    (b y h : Fin s→K) (D : K[X]) (degree : D.degree<(3:WithBot ℕ))
    {a d : K} (a0 : a≠0) (d0 : d≠0) (ad : a≠d)
    (first : D.eval a=0) (second : D.eval d=0)
    (gEq : (3:K) • mat A.transpose (quadraticShadow b y h)=diag y (quadraticShadow b y h))
    (ygEq : (4:K) • mat A.transpose (diag y (quadraticShadow b y h))=
      diag y (diag y (quadraticShadow b y h))+(fun i=>D.eval (y i)*h i))
    (hMoment : (∑ i,y i*h i)=0) (bMoment : (∑ i,y i^3*b i)≠0) :
    False := by
  let G := quadraticShadow b y h
  have ygZero : diag y G=0 := by
    by_cases gone : G=0
    · rw [gone,map_zero]
    obtain ⟨i,live,later,advance⟩ := exists_strict_transpose_support_ceiling strict gone
    have pivot := congrFun gEq i
    change (3:K)*mat A.transpose G i=y i*G i at pivot
    rw [advance,mul_zero] at pivot
    have yi : y i=0 := (mul_eq_zero.mp pivot.symm).resolve_right live
    have trueH : h i≠0 := by
      intro hz
      apply live
      change h i+y i^2*b i=0
      rw [yi,hz,zero_pow (by decide : 2≠0),zero_mul,add_zero]
    have advYG : mat A.transpose (diag y G) i=0 :=
      strict_transpose_zero_at_support_ceiling strict (fun j p=> by
        rw [diag_apply,later j p,mul_zero])
    have read := congrFun ygEq i
    change (4:K)*mat A.transpose (diag y G) i=
      y i*(y i*G i)+D.eval (y i)*h i at read
    rw [advYG,mul_zero,yi,zero_mul,zero_add] at read
    have third : D.eval 0=0 := (mul_eq_zero.mp read.symm).resolve_right trueH
    have Dzero := degree_lt_three_zero_of_zero_two_nonzero degree a0 d0 ad third first second
    apply strict_transpose_diagonal_supported_zero strict 4 y (diag y G)
      (fun i z=>by rw [diag_apply,z,zero_mul])
    rw [show (4:K)•mat A.transpose (diag y G)=
      diag y (diag y G)+(fun i=>D.eval (y i)*h i) from ygEq]
    simp [Dzero] <;> rfl
  have eq : (∑ i,y i^3*b i)=0 := by
    have summation : (∑ i,y i*h i)+(∑ i,y i^3*b i)=∑ i,(diag y G) i := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change y i*h i+y i^3*b i=y i*(h i+y i^2*b i)
      ring
    rw [ygZero,hMoment,zero_add] at summation
    simpa using summation
  exact bMoment eq

#print axioms degree_lt_three_zero_of_zero_two_nonzero
#print axioms raw_original_affine_zero_impossible

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
