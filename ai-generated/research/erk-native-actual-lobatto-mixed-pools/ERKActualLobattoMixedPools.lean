module

public import ERKActualLowReverseBands
public import RKEffectivePhysicalPools
public import RKFixedLobattoPolynomial
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The true low quadratic row kills the fixed-grid mixed pools -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint FixedLobattoDoubling
open scoped Matrix BigOperators Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

private theorem reflected_power_mem {j : ℕ} {v : Fin s→K} (vv : v∈treeSpace A j)
    (k : ℕ) : (fun i=>(reflectedClock A i)^k*v i)∈treeSpace A (j+k) := by
  induction k with
  | zero => simpa using vv
  | succ k ih =>
    have next := reflectedClock_treeSpace A (j+k) ih
    change diag (reflectedClock A) (fun i=>(reflectedClock A i)^k*v i)∈
      treeSpace A (j+k+1) at next
    have e : diag (reflectedClock A) (fun i=>(reflectedClock A i)^k*v i)=
        (fun i=>(reflectedClock A i)^(k+1)*v i) := by
      ext i
      simp only [diag_apply,pow_succ',mul_assoc]
    rw [e] at next
    exact next

/-- Seven first residual moments are already paid at tree grade nine. -/
theorem actual_quadratic_reflected_first_moments (ho : HasOrder 12 A b) :
    ∀ k<7,(∑ i : Fin s,quadraticSeed A b i*(reflectedClock A i)^k)=0 := by
  intro k hk
  have paid := reflectedStageRow_annih ho 9 1 (by decide)
  have mem := reflected_power_mem (one_mem_treeSpace A 0) k
  have h := mem_annih.mp paid _ (treeSpace_mono A (by omega) mem)
  simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using h

/-- An actual grade-six terminal coordinate at a nonzero output
weight annihilates every true quartic pure terminal read. -/
theorem actual_quartic_zero_at_literal_terminal (ho : HasOrder 12 A b)
    {t : Fin s} (live : b t≠0) (axis : coordinate (K:=K) t∈treeSpace A 6)
    {w : Fin s→K} (quartic : w∈zeroSpace A 4) : w t=0 := by
  have prod : w*coordinate (K:=K) t∈zeroSpace A 10 :=
    zeroSpace_mul_treeSpace ho (by decide) quartic axis
  have z := LinearMap.mem_ker.mp (probe_zeroSpace ho (by decide : 0+10+1≤12) prod)
  have e : row b (w*coordinate (K:=K) t)=row (fun i=>b i*w i) (coordinate (K:=K) t) := by
    simp only [row_apply,dotProduct,Pi.mul_apply,mul_assoc]
  change probe A b 0 (w*coordinate (K:=K) t)=0 at z
  have form : probe A b 0=row b := by ext v; simp [probe]
  rw [form,e,row_coordinate] at z
  exact (mul_eq_zero.mp z).resolve_left live

/-- A grade-j annihilator paired with a genuine degree-four
head pays all reflected mixed moments through degree j-4. -/
theorem actual_quartic_mixed_moments_of_annihilator {j : ℕ}
    {z w : Fin s→K} (paid : z∈annih (treeSpace A j))
    (quartic : w∈zeroSpace A 4) (k : ℕ) (budget : 4+k≤j) :
    (∑ i : Fin s,(z i*w i)*(reflectedClock A i)^k)=0 := by
  have m := reflected_power_mem (zeroSpace_le_treeSpace A 4 quartic) k
  have vanish := mem_annih.mp paid _ (treeSpace_mono A budget m)
  simp only [row_apply,dotProduct] at vanish
  rw [←vanish]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- At a foreign nonzero clock the zero-numerator actual marker
supplies the full numerical fibre indicator modulo the literal
terminal. A true degree-eight product kills the mixed pool of
any original grade-eight annihilator with a genuine quartic. -/
theorem actual_lobatto_mixed_annihilator_pool_is_root
    (ho : HasOrder 12 A b)
    {U : Submodule K (Fin s→K)} (stable : U.map (diag (nodes A))≤U)
    (pure : U≤zeroSpace A 4)
    {w z : Fin s→K} (quartic : w∈zeroSpace A 4)
    (paid : z∈annih (treeSpace A 8))
    {t : Fin s} (live : b t≠0) (axis : coordinate (K:=K) t∈treeSpace A 6)
    {u : Fin s→K} (uU : u∈U)
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i)
    (a : K) (nonzero : physicalClockPool (reflectedClock A) (fun i=>z i*w i) a≠0) :
    (reflectedMixedPolynomial K).eval a=0 := by
  let c := nodes A
  let y := reflectedClock A
  have wt : w t=0 := actual_quartic_zero_at_literal_terminal ho live axis quartic
  rw [reflected_mixed_eval,mul_eq_zero]
  by_contra! off
  have xa : 1-a≠0 := sub_ne_zero.mpr (sub_ne_zero.mp off.1).symm
  have nd : interiorQuintic (1-a)≠0 := by
    rw [interiorQuintic_reflect]
    exact neg_ne_zero.mpr off.2
  let q := (1-a)*interiorQuintic (1-a)
  have q0 : q≠0 := mul_ne_zero xa nd
  let v := blockMask c (1-a) u
  have vU : v∈U := clock_mask_invariant
    (fun _ hv => stable (Submodule.mem_map_of_mem hv)) _ _ uU
  have vpure : v*w∈zeroSpace A 8 := zeroSpace_mul (pure vU) quartic
  have vanish := mem_annih.mp paid _ (zeroSpace_le_treeSpace A 8 vpure)
  have eqClock (i : Fin s) : c i=1-a ↔ y i=a := by
    change nodes A i=1-a ↔ 1-nodes A i=a
    constructor <;> intro e <;> linear_combination -e
  have piece (i : Fin s) : v i*w i=q*(if y i=a then w i else 0) := by
    by_cases yi : y i=a
    · have ce := (eqClock i).mpr yi
      rw [ite_eq_left yi]
      change blockMask c (1-a) u i*w i=q*w i
      rw [blockMask,ite_eq_left ce]
      by_cases atT : i=t
      · subst i
        rw [wt,mul_zero,mul_zero]
      · have e := marker i
        change c i*interiorQuintic (c i)=coordinate (K:=K) t i+u i at e
        have quiet : coordinate (K:=K) t i=0 := by
          classical
          simp [coordinate,atT]
        rw [ce,quiet,zero_add] at e
        rw [←e]
    · have co : c i≠1-a := fun h=>yi ((eqClock i).mp h)
      simp [v,blockMask,co,yi]
  have combined : row z (v*w)=q*physicalClockPool y (fun i=>z i*w i) a := by
    simp only [row_apply,dotProduct,Pi.mul_apply,physicalClockPool,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [piece]
    by_cases hit : y i=a <;> simp only [hit,ite_self,if_false,ite_eq_right,ite_eq_left,mul_zero] <;> ring
  rw [combined] at vanish
  exact nonzero ((mul_eq_zero.mp vanish).resolve_left q0)

/-- All actual quadratic residual mixed pools vanish. Its six
genuine moments detect the degree-six reflected hull. -/
theorem actual_zero_numerator_lobatto_mixed_pools
    (ho : HasOrder 12 A b)
    {U : Submodule K (Fin s→K)} (stable : U.map (diag (nodes A))≤U)
    (pure : U≤zeroSpace A 4)
    {w : Fin s→K} (quartic : w∈zeroSpace A 4)
    {t : Fin s} (live : b t≠0) (axis : coordinate (K:=K) t∈treeSpace A 6)
    {u : Fin s→K} (uU : u∈U)
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i) :
    ∀ a,physicalClockPool (reflectedClock A) (fun i=>quadraticSeed A b i*w i) a=0 := by
  have pay : quadraticSeed A b∈annih (treeSpace A 9) := reflectedStageRow_annih ho 9 1 (by decide)
  have pay8 : quadraticSeed A b∈annih (treeSpace A 8) := by
    apply mem_annih.mpr
    intro v hv
    exact mem_annih.mp pay v (treeSpace_mono A (by decide) hv)
  apply all_signed_physical_pools_zero_of_nodal_hull (reflectedClock A)
    (fun i=>quadraticSeed A b i*w i) (reflected_mixed_ne_zero K) 6
    (reflected_mixed_degree_le K)
  · exact actual_lobatto_mixed_annihilator_pool_is_root ho stable pure quartic pay8 live axis uU marker
  · intro k hk
    exact actual_quartic_mixed_moments_of_annihilator pay quartic k (by omega)

#print axioms actual_quartic_mixed_moments_of_annihilator
#print axioms actual_lobatto_mixed_annihilator_pool_is_root
#print axioms actual_quadratic_reflected_first_moments
#print axioms actual_zero_numerator_lobatto_mixed_pools

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
