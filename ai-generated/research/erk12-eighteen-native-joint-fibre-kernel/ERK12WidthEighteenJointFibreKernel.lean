module
public import ERK12WidthEighteenNoSpillFibres
public import ERK12ProtectedClockPools
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Clock pools with exactly two possible nonzero coordinate products
are the sum of those two actual products. -/
theorem clock_pool_of_two {s : ℕ} {b c v : Fin s→K} {a : K} {i j : Fin s}
    (ij : i≠j) (ci : c i=a) (cj : c j=a)
    (extra : ∀ k,k≠i → k≠j → c k=a → b k*v k=0) :
    clockCharge b c v a=b i*v i+b j*v j := by
  classical
  let f : Fin s→K := fun k=>b k*clockPart c a v k
  have sum : (∑ k∈({i,j}:Finset (Fin s)),f k)=∑ k,f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ out
    have ki : k≠i := fun eq=>out (by simp [eq])
    have kj : k≠j := fun eq=>out (by simp [eq])
    by_cases kk : c k=a
    · simpa [f,clockPart,kk] using extra k ki kj kk
    · simp [f,clockPart,kk]
  change (∑ k,f k)=_
  rw [←sum,Finset.sum_insert (by simp [ij]),Finset.sum_singleton]
  simp [f,clockPart,ci,cj]

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Literal uniqueness among physically living peers only. No raw
numeric labels are deleted or constrained by this premise. -/
def LiveClockInjective (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Prop :=
  ∀ i j,b i≠0 → b j≠0 → reflectedClock A i=reflectedClock A j → i=j

theorem actual_distinct_living_pool_kernel (distinct : LiveClockInjective A b)
    {v : Fin 18→K} (purePools : ∀ z,clockCharge b (reflectedClock A) v z=0) :
    v∈ghostSpace b := by
  apply mem_ghostSpace.mpr
  intro i
  by_contra bi
  have zero := purePools (reflectedClock A i)
  obtain ⟨j,ne,cj,bj⟩ := zero_clock_pool_has_other zero rfl bi
  exact ne (distinct j i (mul_ne_zero_iff.mp bj).1 (mul_ne_zero_iff.mp bi).1 cj)

variable [CharZero K]

/-- In the genuine no-spill chart, the exact b- and h-pool kernel
has no living coordinates. The potentially interfering raw h taps
are excluded by the actual same-clock raw/living guard, not ignored. -/
theorem actual_noSpill_joint_pool_kernel
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b) {v : Fin 18→K}
    (bZero : ∀ z,clockCharge b (reflectedClock A) v z=0)
    (hZero : ∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) v z=0) :
    v∈ghostSpace b := by
  let c := reflectedClock A
  let h := quadraticSeed A b
  apply mem_ghostSpace.mpr
  intro i
  by_contra liveI
  have bI := (mul_ne_zero_iff.mp liveI).1
  obtain ⟨j,ji,cj,liveJ⟩ :=
    zero_clock_pool_has_other (bZero (c i)) rfl liveI
  have ij := Ne.symm ji
  have bJ := (mul_ne_zero_iff.mp liveJ).1
  have raw (k : Fin 18) (ki : k≠i) (kj : k≠j) (ck : c k=c i) : b k=0 := by
    by_contra bK
    exact actual_noSpill_no_three_live_peers ha ho f6 no ij ki.symm kj.symm bI bJ bK cj ck
  have silence (k : Fin 18) (ki : k≠i) (kj : k≠j) (ck : c k=c i) : h k=0 :=
    actual_noSpill_two_live_raw_silent ha ho f6 no ij bI bJ cj (raw k ki kj ck) ck
  have bPair : b i*v i+b j*v j=0 :=
    (clock_pool_of_two (b:=b) (v:=v) ij rfl cj
      (fun k ki kj ck=>by rw [raw k ki kj ck,zero_mul])).symm.trans (bZero (c i))
  have hPair : h i*v i+h j*v j=0 :=
    (clock_pool_of_two (b:=h) (v:=v) ij rfl cj
      (fun k ki kj ck=>by rw [silence k ki kj ck,zero_mul])).symm.trans (hZero (c i))
  have det : b i*h j-h i*b j≠0 := by
    intro degenerate
    apply actual_noSpill_two_live_ratio_distinct ha ho f6 no ij bI bJ cj
    apply (div_eq_div_iff bI bJ).mpr
    change h i*b j=h j*b i
    linear_combination -degenerate
  have factor : (b i*h j-h i*b j)*v i=0 := by
    linear_combination h j*bPair-b j*hPair
  have vI := (mul_eq_zero.mp factor).resolve_left det
  exact liveI (by rw [vI,mul_zero])

#print axioms clock_pool_of_two
#print axioms actual_distinct_living_pool_kernel
#print axioms actual_noSpill_joint_pool_kernel

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
