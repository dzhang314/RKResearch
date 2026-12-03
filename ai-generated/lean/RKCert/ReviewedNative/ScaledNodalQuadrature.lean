module

public import RKResearch.OrderConditions
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.ScaledNodalQuadrature
open scoped BigOperators Matrix
variable {I K : Type*} [Fintype I] [Field K]

def weight : ℕ → ℤ
  | 0 => 840 | 1 => 420 | 2 => 280 | 3 => 210
  | 4 => 168 | 5 => 140 | 6 => 120 | 7 => 105 | _ => 0

def prodAt (S t : K) : List K→K
  | [] => 1
  | x::xs => (S*t-x)*prodAt S t xs

def read (S : K) (f : ℕ→K) : List K→ℕ→K
  | [], k => f k
  | x::xs, k => S*read S f xs (k+1)-x*read S f xs k

theorem prodAt_zero (S t : K) {xs : List K} (inside : S*t∈xs) : prodAt S t xs=0 := by
  induction xs with
  | nil => simp at inside
  | cons x xs ih =>
    rcases List.mem_cons.mp inside with h|h
    · rw [prodAt,h,sub_self,zero_mul]
    · rw [prodAt,ih h,mul_zero]

theorem moment {b c : I→K} (quad : HasQuadratureOrder 8 b c) {k : ℕ} (lim : k<8) :
    (weight k:K)=∑ i,840*b i*c i^k := by
  classical
  have scalar:=quad k lim
  change ((k+1:ℕ):K)*(∑ i,b i*c i^k)=1 at scalar
  have mult : (weight k:K)*((k+1:ℕ):K)=840:=by interval_cases k <;> norm_num [weight]
  calc
    (weight k:K)=(weight k:K)*(((k+1:ℕ):K)*∑ i,b i*c i^k):=by rw [scalar,mul_one]
    _=∑ i,840*b i*c i^k:=by simp only [←mul_assoc,mult,Finset.mul_sum]

theorem read_quadrature {b c : I→K} (quad : HasQuadratureOrder 8 b c) (S : K) (xs : List K) (k : ℕ)
    (lim : k+xs.length<8) : read S (fun j=>(weight j:K)) xs k=∑ i,840*b i*c i^k*prodAt S (c i) xs := by
  classical
  induction xs generalizing k with
  | nil => simpa [read,prodAt] using (moment quad (show k<8 by simpa using lim))
  | cons a xs ih =>
    simp only [List.length_cons] at lim
    rw [read,ih (k+1) (by omega),ih k (by omega),Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [prodAt,pow_succ]
    ring

/-- A possibly repeated scaled nodal factor kills the literal physical
quadrature. The individual b entries need not be nonzero. -/
theorem quadratic_nodal {b c : I→K} (quad : HasQuadratureOrder 8 b c) (S U V : K) (xs : List K)
    (len : xs.length=5) (support : ∀ i,b i≠0 → c i^2-U*c i+V=0 ∨ S*c i∈xs) :
    let rr:=read S (fun j=>(weight j:K)) xs
    rr 2-U*rr 1+V*rr 0=0 := by
  classical
  change read _ _ _ _-U*read _ _ _ _+V*read _ _ _ _=0
  rw [read_quadrature quad S xs 2 (by omega),read_quadrature quad S xs 1 (by omega),
    read_quadrature quad S xs 0 (by omega),Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  by_cases live : b i=0
  · simp [live]
  · have eq : 840*b i*c i^2*prodAt S (c i) xs-U*(840*b i*c i^1*prodAt S (c i) xs)+
        V*(840*b i*c i^0*prodAt S (c i) xs)=
        840*b i*(c i^2-U*c i+V)*prodAt S (c i) xs:=by ring
    rw [eq]
    rcases support i live with hit|site
    · rw [hit,mul_zero,zero_mul]
    · rw [prodAt_zero S (c i) site,mul_zero]

end RKResearch.Certified.ScaledNodalQuadrature
