module
public import ERK12ProtectedClockPools

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}
variable {S : Finset (Fin s)} {c h v : Fin s→K}

/-- With literal injectivity only among supported physical rows,
the signed pool at a retained coordinate is its individual read. -/
theorem distinct_supported_clockCharge_at
    (injective : Set.InjOn c (S : Set (Fin s)))
    (support : ∀ i∉S,v i=0) {i : Fin s} (there : i∈S) :
    clockCharge h c v (c i)=h i*v i := by
  classical
  rw [clockCharge,row_apply,dotProduct,Finset.sum_eq_single i]
  · simp [clockPart]
  · intro j _ ne
    by_cases jj : j∈S
    · have diff : c j≠c i := fun eq=>ne (injective jj there eq)
      simp [clockPart,diff]
    · simp [clockPart,support j jj]
  · simp

theorem distinct_supported_zero_of_small_moments
    (injective : Set.InjOn c (S : Set (Fin s))) (active : ∀ i∈S,h i≠0)
    (support : ∀ i∉S,v i=0)
    (marks : ∀ k<S.card,clockMoment h c v k=0) : v=0 := by
  have card : (allPoolSites h c v).card≤S.card :=
    (Finset.card_le_card (allPoolSites_subset_slots support)).trans Finset.card_image_le
  have pots := clock_pools_zero_of_moments h c v S.card card marks
  ext i
  by_cases inside : i∈S
  · have goal := pots (c i)
    rw [distinct_supported_clockCharge_at injective support inside] at goal
    exact (mul_eq_zero.mp goal).resolve_left (active i inside)
  · exact support i inside

/-- A nonzero vector orthogonal to the first card(S)−1 clock
moments has a nonzero actual coordinate at *every* supported site.
No cardinal derivative, sign, or nonlinear weight is divided out. -/
theorem distinct_supported_penultimate_moments_full_support
    (injective : Set.InjOn c (S : Set (Fin s))) (active : ∀ i∈S,h i≠0)
    (support : ∀ i∉S,v i=0) (nonzero : v≠0)
    (marks : ∀ k<S.card-1,clockMoment h c v k=0)
    {i : Fin s} (there : i∈S) : v i≠0 := by
  intro gone
  classical
  have small : ∀ j∉S.erase i,v j=0 := by
    intro j absent
    by_cases same : j=i
    · rwa [same]
    · exact support j (fun jS=>absent (Finset.mem_erase.mpr ⟨same,jS⟩))
  have sub : (↑(S.erase i) : Set (Fin s)) ⊆ (S : Set (Fin s)) :=
    fun _ e=>(Finset.mem_erase.mp e).2
  have paid (k : ℕ) (lt : k<(S.erase i).card) : clockMoment h c v k=0 := by
    rw [Finset.card_erase_of_mem there] at lt
    exact marks k lt
  exact nonzero (distinct_supported_zero_of_small_moments (injective.mono sub)
    (fun j hj=>active j (sub hj)) small paid)

private def momentMap (h c : Fin s→K) (k : ℕ) : (Fin s→K)→ₗ[K] K :=
  (row h).comp (diag (fun i=>c i^k))

/-- If a pointwise scaled version and the original nonzero vector
both kill their first n−1 true h-moments on n active distinct
sites, that scalar multiplier is constant on the entire bank.
The proof removes the anchor coordinate before applying the
same small-support detection lemma. -/
theorem distinct_supported_common_multiplier
    (injective : Set.InjOn c (S : Set (Fin s))) (active : ∀ i∈S,h i≠0)
    (support : ∀ i∉S,v i=0) (nonzero : v≠0) (multiplier : Fin s→K)
    (marks : ∀ k<S.card-1,clockMoment h c v k=0)
    (scaled : ∀ k<S.card-1,clockMoment h c (diag multiplier v) k=0)
    {a : Fin s} (anchor : a∈S) :
    ∀ i∈S, multiplier i=multiplier a := by
  classical
  let d := diag multiplier v-(multiplier a)•v
  have dAt : d a=0 := by
    change (multiplier a)*v a-(multiplier a)*v a=0
    exact sub_self _
  have dSupport : ∀ i∉S.erase a,d i=0 := by
    intro i absent
    by_cases e : i=a
    · rwa [e]
    · have off : i∉S := fun there=>absent (Finset.mem_erase.mpr ⟨e,there⟩)
      change multiplier i*v i-multiplier a*v i=0
      rw [support i off,mul_zero,mul_zero,sub_self]
  have dMark (k : ℕ) (lt : k<(S.erase a).card) : clockMoment h c d k=0 := by
    rw [Finset.card_erase_of_mem anchor] at lt
    change momentMap h c k (diag multiplier v-(multiplier a)•v)=0
    rw [map_sub,map_smul,smul_eq_mul]
    change clockMoment h c (diag multiplier v) k-multiplier a*clockMoment h c v k=0
    rw [marks k lt,scaled k lt,mul_zero,sub_self]
  have sub : (↑(S.erase a) : Set (Fin s)) ⊆ (S : Set (Fin s)) :=
    fun _ j=>(Finset.mem_erase.mp j).2
  have z : d=0 := distinct_supported_zero_of_small_moments (injective.mono sub)
    (fun i j=>active i (sub j)) dSupport dMark
  intro i ini
  have vi := distinct_supported_penultimate_moments_full_support injective active support nonzero marks ini
  have read := congrFun z i
  change multiplier i*v i-multiplier a*v i=0 at read
  exact mul_right_cancel₀ vi (sub_eq_zero.mp read)

#print axioms distinct_supported_zero_of_small_moments
#print axioms distinct_supported_penultimate_moments_full_support
#print axioms distinct_supported_common_multiplier

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
