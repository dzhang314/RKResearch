module

public import RKCert.ReviewedNative.MarkedQuadraturePooling
import Mathlib.Tactic.Ring

@[expose] public section
/-! A monic polynomial of degree one beyond the paid moment range has
the same error as its top monomial. Other, lower-degree polynomial
tests need no correction. The nodes may coincide. -/
namespace RKResearch.Certified.MarkedQuadrature
open ScaledNodalQuadrature
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Field K]

theorem read_moments (w c : I→K) (xs : List K) (k : ℕ) :
    ScaledNodalQuadrature.read 1 (MarkedQuadrature.moment w c) xs k=∑i,(w i*c i^k)*prodAt 1 (c i) xs := by
  induction xs generalizing k with
  | nil=>simp [ScaledNodalQuadrature.read,prodAt,MarkedQuadrature.moment]
  | cons a xs ih=>
    rw [ScaledNodalQuadrature.read,one_mul,ih (k+1),ih k,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [prodAt,one_mul,pow_succ]
    ring

theorem read_agrees {f h : ℕ→K} (xs : List K) (k : ℕ)
    (same : ∀j,k≤j→j≤k+xs.length→f j=h j) : ScaledNodalQuadrature.read 1 f xs k=ScaledNodalQuadrature.read 1 h xs k := by
  induction xs generalizing k with
  | nil=>exact same k (by omega) (by simp)
  | cons a xs ih=>
    simp only [List.length_cons] at same
    rw [ScaledNodalQuadrature.read,ScaledNodalQuadrature.read,ih (k+1) (fun j lo hi=>same j (by omega) (by omega)),
      ih k (fun j lo hi=>same j lo (by omega))]

theorem read_top_displacement {f h : ℕ→K} (xs : List K) (k : ℕ)
    (same : ∀j,k≤j→j<k+xs.length→f j=h j) :
    ScaledNodalQuadrature.read 1 f xs k-ScaledNodalQuadrature.read 1 h xs k=f (k+xs.length)-h (k+xs.length) := by
  induction xs generalizing k with
  | nil=>simp [ScaledNodalQuadrature.read]
  | cons a xs ih=>
    simp only [List.length_cons] at same ⊢
    have low:=read_agrees xs k (fun j lo hi=>same j lo (by omega))
    have high:=ih (k+1) (fun j lo hi=>same j (by omega) (by omega))
    rw [show k+(xs.length+1)=k+1+xs.length by omega,←high]
    simp only [ScaledNodalQuadrature.read,one_mul,low]
    ring

theorem read_zero_list (xs : List K) (k : ℕ) : ScaledNodalQuadrature.read 1 (fun _=>(0:K)) xs k=0 := by
  induction xs generalizing k with
  | nil=>rfl
  | cons a xs ih=>rw [ScaledNodalQuadrature.read,ih,ih,one_mul,mul_zero,sub_self]

theorem Merged.mark_test {w h v c : I→K} (pay : Merged w h v c) (xs : List K) (deg : xs.length≤5) :
    ∑i,h i*prodAt 1 (c i) xs=0 := by
  have eq:=read_moments h c xs 0
  have z:=read_agrees xs 0 (f:=MarkedQuadrature.moment h c) (h:=fun _=>(0:K))
    (fun j _ hi=>pay.marked j (by omega))
  simpa only [pow_zero,mul_one] using eq.symm.trans (z.trans (read_zero_list xs 0))

theorem Merged.center_square {w h v c : I→K} (pay : Merged w h v c) (a : K) (k : ℕ) (hk : k≤2) :
    ∑i,v i*((c i-a)*c i^k)=0 := by
  calc
    _=MarkedQuadrature.moment v c (k+1)-a*MarkedQuadrature.moment v c k:=by
      unfold MarkedQuadrature.moment
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _=0:=by rw [pay.square _ (by omega),pay.square _ (by omega),mul_zero,sub_self]

end RKResearch.Certified.MarkedQuadrature
