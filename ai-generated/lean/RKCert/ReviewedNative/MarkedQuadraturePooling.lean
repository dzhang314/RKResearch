module

public import RKCert.ReviewedNative.MarkedQuadratureReflection
public import RKCert.ReviewedNative.MergeEqualRows
import Mathlib.Tactic.Ring

@[expose] public section
/-! Merge weights, weighted marks, and weighted squares separately at
one repeated clock. The singleton square relation is not asserted at
the merged pair, even when its total weight is nonzero. -/
namespace RKResearch.Certified.MarkedQuadrature
open Graded
open scoped BigOperators
variable {I J K : Type*} [Fintype I] [Fintype J] [CommRing K]

theorem Paid.relabel (e : I≃J) {b c q : J→K} (h : Paid b c q) :
    Paid (b ∘ e) (c ∘ e) (q ∘ e) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    exact (e.sum_comp (fun j=>840*b j*c j^k)).trans (h.mass k hk)
  · intro k hk
    exact (e.sum_comp (fun j=>(b j*q j)*c j^k)).trans (h.marked k hk)
  · intro k hk
    exact (e.sum_comp (fun j=>(b j*(q j*q j))*c j^k)).trans (h.square k hk)

structure Merged (w h v c : I→K) : Prop where
  mass : ∀k≤7,moment (fun i=>840*w i) c k=(ScaledNodalQuadrature.weight k:K)
  marked : ∀k≤5,moment h c k=0
  square : ∀k≤3,moment v c k=0

theorem moment_scale (t : K) (b c : I→K) (k : ℕ) :
    moment (fun i=>t*b i) c k=t*moment b c k := by
  unfold moment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>mul_assoc _ _ _)

theorem merge_moment {n : ℕ} (j : Fin (n+1)) (a : Fin n) (v c : Fin (n+1)→K)
    (rep : c j=c (j.succAbove a)) (k : ℕ) :
    moment (mergeCoefficient j a v) (c ∘ j.succAbove) k=moment v c k :=
  sum_merge_coefficient j a v (fun i=>c i^k) (congrArg (fun t : K=>t^k) rep)

theorem Paid.merge {n : ℕ} (j : Fin (n+1)) (a : Fin n) {b q c : Fin (n+1)→K}
    (h : Paid b c q) (rep : c j=c (j.succAbove a)) :
    Merged (mergeCoefficient j a b) (mergeCoefficient j a (b*q))
      (mergeCoefficient j a (b*(q*q))) (c ∘ j.succAbove) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [moment_scale,merge_moment j a b c rep,←moment_scale]
    exact h.mass k hk
  · intro k hk
    exact (merge_moment j a (b*q) c rep k).trans (h.marked k hk)
  · intro k hk
    exact (merge_moment j a (b*(q*q)) c rep k).trans (h.square k hk)

theorem singleton_square {n : ℕ} (j : Fin (n+1)) (a i : Fin n) (b q : Fin (n+1)→K) (apart : i≠a) :
    mergeCoefficient j a b i*mergeCoefficient j a (b*(q*q)) i=(mergeCoefficient j a (b*q) i)^2 := by
  simp only [mergeCoefficient,ite_eq_right apart,add_zero,Pi.mul_apply]
  ring

end RKResearch.Certified.MarkedQuadrature
