module

public import RKEvenMeasuredThreePaidRanks
public import ERKActualReverseNormalization
public import RKReverseLowMerge
public import RKCert.ReviewedNative.NativeClockStaircase
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Actual localized low rows without asserting a fourth reverse rank -/
namespace RKResearch.Certified.Graded.Reverse.TwoNode

open RKResearch Module Reverse RKCert.OneEscape
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

private theorem chart_coeff_one {y d g v : (Fin s → K)}
    (hv : v∈chain (diag y) (K ∙ d) g 1) :
    ∃ a b : K, ∀ i, v i=a*d i+b*g i := by
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,fun i => by simp⟩

private theorem chart_coeff_two {y d g v : (Fin s → K)}
    (hv : v∈chain (diag y) (K ∙ d) g 2) :
    ∃ a b c : K, ∀ i, v i=a*d i+(b+c*y i)*g i := by
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,b,hx⟩ := chart_coeff_one hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,c,fun i => by simp [hx]; ring⟩

/-- A single actual quadratic clock, together with the three truly
paid low reflected ranks, gives all four merged-input comparisons.
The first nonzero reflected living pivot, the one of greatest physical
index, fixes the quadratic clock and the calibrated constants. No
putative fourth reverse rank is used. -/
theorem localized_low_reverse_rows_of_three_paid_ranks
    (strict : ∀ i l,i≤l→A i l=0) (ho : HasOrder p A b) (pay : 2≤p)
    (B : ThreePaidReverseRanks A b) {a : K}
    (loc : ∀ i,reflectedClock A i≠a → quadraticSeed A b i=0) :
    a≠0 ∧ LocalizedLowRows (mat A.transpose) (reflectedClock A) b
      (lowNormalizedResidual A b 1) (mat A.transpose (lowNormalizedResidual A b 1)) a ∧
    ∃ i : Fin s,reflectedClock A i≠0 ∧ b i≠0 ∧ reflectedClock A i=a ∧
      ∀ j,i<j → reflectedClock A j*b j=0 := by
  let N := mat A.transpose
  let y := reflectedClock A
  let Y := diag y
  let d := lowNormalizedResidual A b 1
  let g := N d
  have locD (i : Fin s) (off : y i≠a) : d i=0 := by
    change (((1+1:ℕ):K)⁻¹:K)*quadraticSeed A b i=0
    rw [loc i off,mul_zero]
  obtain ⟨j,hy,hb,hbefore,hdi,hnj⟩ := greatest_reflected_low_pivot strict ho pay
  have hya : y j=a := by by_contra h; exact hnj (locD j h)
  have a0 : a≠0 := by
    have hyHere : y j≠0 := hy
    rwa [hya] at hyHere
  have s0 : back A b 0=(⊥ : Submodule K (Fin s→K)) := by
    change (K∙firstSeed A b)=⊥
    rw [B.firstZero,Submodule.span_zero_singleton]
  have toSeed : (K∙d : Submodule K (Fin s→K))=K∙quadraticSeed A b := by
    change (K∙((2:K)⁻¹ • quadraticSeed A b) : Submodule K (Fin s→K))=_
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num))]
  have b1 : back A b 1=K∙d := by
    change back A b 0⊔(back A b 0).map N⊔(back A b 0).map Y⊔(K∙quadraticSeed A b)=_
    rw [s0,toSeed]
    simp
  have eigen : Y d=a•d := by
    ext i
    change y i*d i=a*d i
    by_cases atA : y i=a
    · rw [atA]
    · rw [locD i atA,mul_zero,mul_zero]
  have clockLine : (K∙d : Submodule K (Fin s→K)).map Y≤K∙d := by
    rw [Submodule.map_span,Set.image_singleton,eigen]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr
      ((K∙d).smul_mem _ (Submodule.mem_span_singleton_self _))
  have b2raw : back A b 2=K∙d⊔K∙g := by
    change back A b 1⊔(back A b 1).map N⊔(back A b 1).map Y⊔(K∙quadraticSeed A b)=_
    rw [b1,←toSeed,show (K∙d : Submodule K (Fin s→K)).map N=K∙g from by
      rw [Submodule.map_span,Set.image_singleton]]
    exact le_antisymm (sup_le (sup_le le_rfl (clockLine.trans le_sup_left)) le_sup_left)
      (le_sup_left.trans le_sup_left)
  have b2 : back A b 2=chain Y (K∙d) g 1 := by simpa [chain] using b2raw
  have joins : back A b 2⊔(back A b 2).map Y=back A b 3 := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (adjointFlag_le_succ (pairCredit A b) 2) (adjointFlag_clock (pairCredit A b) 2))
    change finrank K (back A b 3)≤finrank K ↥(back A b 2⊔(back A b 2).map Y)
    have step : back A b 2<back A b 2⊔(back A b 2).map Y :=
      lt_of_le_of_ne le_sup_left (fun eq=>B.twoEscapes (le_sup_right.trans eq.ge))
    have gain := Submodule.finrank_lt_finrank_of_lt step
    rw [(B.exactRanks 2 (by decide)).1] at gain
    rw [(B.exactRanks 3 (by decide)).1]
    omega
  have b3 : back A b 3=chain Y (K∙d) g 2 := by
    rw [←joins,b2,clock_chain_next clockLine (by decide)]
  have pw (k : ℕ) (hk : 0<k) (i : Fin s) (hi : j < i) : powerWeight y b k i=0 := by
    have h := hbefore i hi
    rcases mul_eq_zero.mp h with h|h
    · change (reflectedClock A i)^k*b i=0; rw [h,zero_pow (by omega),zero_mul]
    · simp [powerWeight,h]
  have pn (k : ℕ) (hk : 0<k) (i : Fin s) (hi : j ≤ i) : N (powerWeight y b k) i=0 :=
    causal_transpose strict i _ (fun t h => pw k hk t (lt_of_le_of_lt hi (Fin.rev_lt_rev.mp h)))
  have primitive (k : ℕ) (i : Fin s) :
      N (powerWeight y b k) i = y i^(k+1)*b i/((k+1:ℕ):K)+lowNormalizedResidual A b k i := by
    have f := low_normalized_residual_apply A b k i
    rw [f]
    ring
  have hd0 (i : Fin s) (hi : j < i) : d i=0 := by
    have he := primitive 1 i
    have hz := pw 2 (by decide) i hi
    change y i^2*b i=0 at hz
    rw [pn 1 (by decide) _ hi.le,hz,zero_div,zero_add] at he
    exact he.symm
  have hg0 (i : Fin s) (hi : j ≤ i) : g i=0 :=
    causal_transpose strict i d (fun t h=>hd0 t (lt_of_le_of_lt hi (Fin.rev_lt_rev.mp h)))
  have hng : N g j=0 := causal_transpose strict _ _ (fun _ h=>hg0 _ (Fin.rev_lt_rev.mp h).le)
  have own (n : ℕ) (pos : 1≤n) (paid : n≤3) :
      lowNormalizedResidual A b n∈back A b n := by
    rw [(B.exactRanks n paid).2]
    have e := adjointFlag_credit (A:=A) (b:=b) (monomialCredit A b) (n-1)
      (monomial_mem_credit (A:=A) (b:=b) (n-1) n (by omega))
    rw [show n-1+1=n by omega] at e
    exact (primitiveBack A b n).smul_mem _ e
  have lc := own 2 (by decide) (by decide)
  have lq := own 3 (by decide) (by decide)
  rw [b2] at lc
  rw [b3] at lq
  obtain ⟨c₀,c₁,cc⟩ := chart_coeff_one lc
  obtain ⟨q₀,q₁,q₂,qq⟩ := chart_coeff_two lq
  have d1 : d∈back A b 1 := by
    rw [b1]
    exact Submodule.mem_span_singleton_self _
  have hg2 : g∈back A b 2 := adjointFlag_transpose (pairCredit A b) 1
    (Submodule.mem_map_of_mem d1)
  have ng3 : N g∈back A b 3 :=
    adjointFlag_transpose (pairCredit A b) 2 (Submodule.mem_map_of_mem hg2)
  rw [b3] at ng3
  obtain ⟨n₀,n₁,n₂,nn⟩ := chart_coeff_two ng3
  change ∀ i, lowNormalizedResidual A b 2 i=c₀*d i+c₁*g i at cc
  change ∀ i, lowNormalizedResidual A b 3 i=q₀*d i+(q₁+q₂*y i)*g i at qq
  change ∀ i, N g i=n₀*d i+(n₁+n₂*y i)*g i at nn
  change d j= -((2:K)⁻¹)* (y j)^2*b j at hdi
  have c₀e : c₀=2*a/3 := by
    apply mul_right_cancel₀ hnj
    have e := primitive 2 j
    rw [pn _ (by decide) _ le_rfl,cc,hg0 _ le_rfl,mul_zero,add_zero] at e
    change 0=y j^3*b j/3+c₀*d j at e
    change c₀*d j=(2*a/3)*d j
    calc c₀*d j = -(y j^3*b j/3) := by linear_combination -e
         _ = _ := by rw [hdi,hya]; ring
  have q₀e : q₀=a^2/2 := by
    apply mul_right_cancel₀ hnj
    have e := primitive 3 j
    rw [pn _ (by decide) _ le_rfl,qq,hg0 _ le_rfl,mul_zero,add_zero] at e
    change 0=y j^4*b j/4+q₀*d j at e
    change q₀*d j=(a^2/2)*d j
    calc q₀*d j = -(y j^4*b j/4) := by linear_combination -e
         _ = _ := by rw [hdi,hya]; ring
  have n₀e : n₀=0 := by
    have e:=nn j; rw [hng,hg0 _ le_rfl,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hnj
  refine ⟨a0,⟨locD,rfl,fun i => primitive 1 i,⟨c₁,?_⟩,
    ⟨q₁,q₂,?_⟩,⟨n₁,n₂,?_⟩⟩,⟨j,hy,hb,hya,hbefore⟩⟩
  · intro i
    calc N (powerWeight y b 2) i = _ := primitive 2 i
         _ = _ := by rw [cc,c₀e]; ring
  · intro i
    calc N (powerWeight y b 3) i = _ := primitive 3 i
         _ = _ := by rw [qq,q₀e]; ring
  · simpa only [n₀e,zero_mul,zero_add] using nn


#print axioms localized_low_reverse_rows_of_three_paid_ranks

end
end RKResearch.Certified.Graded.Reverse.TwoNode
end
