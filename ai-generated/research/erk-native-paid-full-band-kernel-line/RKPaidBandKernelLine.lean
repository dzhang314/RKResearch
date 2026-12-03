module

public import RKCodimTwoKernelLine
public import RKPaidReversePhysicalPort
public import RKCert.ReviewedNative.WeightedClockBand
public import RKCert.ReviewedNative.EndpointCauchy

@[expose] public section

/-! Physical stage axes in a paid rank-two increment with a full
quadratic weighted band. No clock pairing or stage sorting is made. -/

namespace RKResearch.Certified.Graded.Reverse.Thin

open RKResearch Polynomial Module RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKResearch.Certified.LinearSlice
open scoped Classical Matrix

noncomputable section

variable {K : Type*} [Field K] {s p m k : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}

private theorem weighted_power_outside_band {c d : Fin (s+1) → K}
    (enough : k < (weightedSites c d).card) :
    weightedEval c d (X^k) ∉ weightedBand c d k := by
  intro h
  obtain ⟨P, pd, hp⟩ := mem_weightedBand.mp h
  have deg : ((X^k : K[X])-P).degree ≤ (k : WithBot ℕ) :=
    by simpa only [max_self] using degree_sub_le_of_le (degree_X_pow_le k) pd.le
  have cast : (k : WithBot ℕ) < ((weightedSites c d).card : WithBot ℕ) := by
    exact_mod_cast enough
  have equal : (X^k : K[X])-P=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (weightedSites c d) (deg.trans_lt cast)
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_weightedSites.mp ha
    have e := congrFun hp i
    rw [weightedEval_apply,weightedEval_apply] at e
    rw [eval_sub,mul_right_cancel₀ hi e,sub_self]
  have same := (sub_eq_zero.mp equal).symm
  rw [same,degree_X_pow] at pd
  exact (lt_irrefl _ pd)

private theorem coordinate_of_band_zero {i : Fin (s+1)}
    (band : annih (treeSpace A (m+1))=
      weightedBand (reflectedClock A) (quadraticSeed A b) k)
    (off : quadraticSeed A b i=0) :
    coordinate (K:=K) i∈treeSpace A (m+1) := by
  rw [←annih_annih (treeSpace A (m+1))]
  apply mem_annih.mpr
  intro w hw
  rw [row_apply,dotProduct_comm,←row_apply,row_coordinate]
  rw [band] at hw
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hw
  rw [weightedEval_apply,off,mul_zero]

/-- The additional power of the original seed supplies the nonzero
quotient functional. An actual live clock-one coordinate identifies its
kernel line; every physical zero-seed axis lies on that same line. -/
theorem actual_band_kernel_line
    (ha : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder p A b)
    (pay : m+k+3≤p) (endPay : 2*m+1≤p)
    (rank : finrank K (treeSpace A (m+1))=finrank K (treeSpace A m)+2)
    (band : annih (treeSpace A (m+1))=
      weightedBand (reflectedClock A) (quadraticSeed A b) k)
    (sites : k < (weightedSites (reflectedClock A) (quadraticSeed A b)).card)
    {t : Fin (s+1)} (live : b t≠0) (unit : nodes A t=1)
    (atZero : quadraticSeed A b t=0)
    {i : Fin (s+1)} (off : quadraticSeed A b i=0) :
    ∃ a : K, coordinate (K:=K) i-a • coordinate t∈treeSpace A m := by
  let D := weightedEval (reflectedClock A) (quadraticSeed A b) (X^k)
  have kill : D∈annih (treeSpace A m) :=
    quadratic_seed_polynomial_annih_paid (m:=m) ho (X^k)
      (by simpa only [natDegree_X_pow] using pay)
  have outside : D∉annih (treeSpace A (m+1)) := by
    rw [band]
    exact weighted_power_outside_band sites
  have leak : ∃ x ∈ treeSpace A (m+1), row D x≠0 := by
    by_contra none
    apply outside
    apply mem_annih.mpr
    intro x hx
    by_contra ne
    exact none ⟨x,hx,ne⟩
  have van (j : Fin (s+1)) (z : quadraticSeed A b j=0) :
      row D (coordinate (K:=K) j)=0 := by
    rw [row_coordinate]
    change weightedEval (reflectedClock A) (quadraticSeed A b) (X^k) j=0
    rw [weightedEval_apply,z,mul_zero]
  exact sub_smul_mem_of_rank_two_step (treeSpace_mono A (Nat.le_succ m)) rank
    (fun x hx => LinearMap.mem_ker.mpr (mem_annih.mp kill x hx)) leak
    (coordinate_of_band_zero band atZero) (van _ atZero)
    (endpoint_coordinate_out ha ho endPay t live unit)
    (coordinate_of_band_zero band off) (van _ off)

/-- The initial terminal-zero condition on a row is propagated to all
original zero-seed sites without requiring a full lower annihilator. -/
theorem actual_band_terminal_zero_row
    (ha : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder p A b)
    (pay : m+k+3≤p) (endPay : 2*m+1≤p)
    (rank : finrank K (treeSpace A (m+1))=finrank K (treeSpace A m)+2)
    (band : annih (treeSpace A (m+1))=
      weightedBand (reflectedClock A) (quadraticSeed A b) k)
    (sites : k < (weightedSites (reflectedClock A) (quadraticSeed A b)).card)
    {t : Fin (s+1)} (live : b t≠0) (unit : nodes A t=1)
    (atZero : quadraticSeed A b t=0) :
    ∀ w∈annih (treeSpace A m), w t=0 →
      ∀ i, quadraticSeed A b i=0 → w i=0 := by
  intro w hw wt i off
  obtain ⟨a, h⟩ := actual_band_kernel_line ha ho pay endPay rank band sites live unit atZero off
  have z := mem_annih.mp hw _ h
  rwa [map_sub,map_smul,row_coordinate,row_coordinate,wt,smul_zero,sub_zero] at z

end
end RKResearch.Certified.Graded.Reverse.Thin
