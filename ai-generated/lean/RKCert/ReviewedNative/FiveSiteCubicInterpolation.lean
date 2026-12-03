module

public import RKCert.ReviewedNative.FiveSiteCommonMoments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.FiveSiteCardinal
open scoped BigOperators
variable {K : Type*} [Field K]

def cubicValue (p : Fin 4→K) (t : K) := p 0+p 1*t+p 2*t^2+p 3*t^3
def fourRead (p : Fin 4→K) (m : ℕ→K) := p 0*m 0+p 1*m 1+p 2*m 2+p 3*m 3

theorem cubic_sum (p : Fin 4→K) (m x : Fin 5→K) :
    (∑ i,m i*cubicValue p (x i))=fourRead p (moment m x) := by
  unfold fourRead moment
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold cubicValue
  ring

theorem affine_signed_sum (m r x : Fin 5→K) (a b : K) :
    (∑ i,m i*(r i*(a+b*x i)))=a*moment (fun i=>m i*r i) x 0+b*moment (fun i=>m i*r i) x 1 := by
  unfold moment
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem zero_cubic_read {p : Fin 4→K} {m x r : Fin 5→K} {a b : K}
    (fit : ∀ i,cubicValue p (x i)=r i*(a+b*x i))
    (orth : ∀ k,k≤1→moment (fun i=>m i*r i) x k=0) :
    fourRead p (moment m x)=0 := by
  rw [←cubic_sum]
  simp only [fit]
  rw [affine_signed_sum,orth 0 (by decide),orth 1 (by decide),mul_zero,mul_zero,zero_add]

theorem unique_quartic_read {p : Fin 4→K} {u v x r : Fin 5→K} {a : K}
    (inj : Function.Injective x) (fit : ∀ i,(x i)^4+cubicValue p (x i)=a*r i)
    (scalar : ∀ k,k≤3→moment u x k=moment v x k)
    (signed : (∑ i,u i*r i)=∑ i,v i*r i) : u=v := by
  have h (m : Fin 5→K) : moment m x 4+fourRead p (moment m x)=a*∑ i,m i*r i:=by
    rw [←cubic_sum,moment,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination m i*fit i
  have hs : fourRead p (moment u x)=fourRead p (moment v x):=by
    rw [fourRead,fourRead,scalar 0 (by decide),scalar 1 (by decide),scalar 2 (by decide),scalar 3 (by decide)]
  apply same_first_five inj
  intro k hk
  by_cases l : k≤3
  · exact scalar k l
  · have e : k=4:=by omega
    rw [e]
    linear_combination h u-h v+a*signed-hs

end RKResearch.Certified.FiveSiteCardinal
