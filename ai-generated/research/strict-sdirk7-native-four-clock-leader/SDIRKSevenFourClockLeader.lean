module
public import SDIRKSevenFourClockRearCuts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem legendre_terminal_coprime (z : K) :
    (10*z^3-188*z^2+675*z-600)*scaledLegendre3 z (z-1)+
      (-10*z^2+108*z-171)*scaledLegendre4 z (z-1)=30 := by
  unfold scaledLegendre3 scaledLegendre4
  ring

theorem actual_scaled_legendre3_square {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K}
    (ho : HasOrder 7 A b) (z : K) :
    (∑ i : Fin 8,b i*(scaledLegendre3 z (clock z A i))^2)=z^6/7 := by
  let M (k : Nat) := ∑ i : Fin 8,b i*(nodes A i)^k
  have hc (i : Fin 8) : clock z A i=z*nodes A i := congrFun (clock_scale z A) i
  have sq : (∑ i : Fin 8,b i*(scaledLegendre3 z (clock z A i))^2)=
      z^6*(400*M 6-1200*M 5+1380*M 4-760*M 3+204*M 2-24*M 1+M 0) := by
    dsimp [M]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc]
    unfold scaledLegendre3
    ring
  have m {k : Nat} (h : k≤6) : M k=1/(k+1:K) := clock_moments_eight ho k h
  rw [sq,m (show 6≤6 by decide),m (show 5≤6 by decide),m (show 4≤6 by decide),m (show 3≤6 by decide),
    m (show 2≤6 by decide),m (show 1≤6 by decide),m (show 0≤6 by decide)]
  norm_num
  ring

/-- The scalar divided-difference leader is earned on the actual live
terminal clock. If the cubic Legendre column vanished there, the
genuine quartic support pencil would be purely cubic and the paid
degree-six square would be both zero and z^6/7. Works over fields of
characteristic zero, with no phase, weight-sign, or distinctness guard. -/
theorem actual_four_clock_D_leader_ne {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T) :
    fourClockD₃ (γ⁻¹)≠0 := by
  let z := γ⁻¹
  obtain ⟨α,β,non,tab⟩ := actual_at_most_four_live_clock_legendre ho cap cover z (inv_ne_zero hγ)
  have b7 := (terminal_chronology ho ha hd hγ).1
  have x7 : clock z A 7=z-1 := by
    have h := rear_bank_clock₀ ho ha hd hγ
    change z*(1-nodes A 7)=1 at h
    rw [congrFun (clock_scale z A) 7]
    change z*nodes A 7=z-1
    linear_combination -h
  intro h
  have a : scaledLegendre3 z (z-1)=0 := by
    change 70*scaledLegendre3 z (z-1)=0 at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have l4n : scaledLegendre4 z (z-1)≠0 := by
    intro q
    have e := legendre_terminal_coprime z
    rw [a,q,mul_zero,mul_zero,add_zero] at e
    norm_num at e
  have tail := tab 7 b7
  rw [x7,a,mul_zero,zero_add] at tail
  have bz : β=0 := (mul_eq_zero.mp tail).resolve_right l4n
  have an : α≠0 := non.resolve_right (fun t=>t bz)
  have p (i : Fin 8) (l : b i≠0) : scaledLegendre3 z (clock z A i)=0 := by
    have e := tab i l
    rw [bz,zero_mul,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left an
  have q : (∑ i : Fin 8,b i*(scaledLegendre3 z (clock z A i))^2)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases t : b i=0
    · rw [t,zero_mul]
    · rw [p i t]; simp
  rw [actual_scaled_legendre3_square ho z] at q
  exact (div_ne_zero (pow_ne_zero _ (inv_ne_zero hγ)) (by norm_num)) q

#print axioms legendre_terminal_coprime
#print axioms actual_scaled_legendre3_square
#print axioms actual_four_clock_D_leader_ne

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
