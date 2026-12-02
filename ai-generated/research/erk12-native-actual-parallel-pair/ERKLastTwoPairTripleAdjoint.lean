module

public import ERKLastTwoPairPaid
public import RKCert.ReviewedNative.EndpointAdjoint

@[expose] public section

/-! # A copied grade-(p−4) kernel pays three reflected adjoints -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]
variable {n p : ℕ}
variable {A : Matrix (Fin (n+1+2)) (Fin (n+1+2)) K} {b : Fin (n+1+2) → K}

/-- All linear rows which vanish on the genuine kernel of a nonzero
one-coordinate-normalized row are multiples of it. -/
theorem exact_row_on_one_kernel {m : ℕ} (r η : Fin m → K) (i : Fin m)
    (nz : η i≠0) (kills : ∀ v, row η v=0 → row r v=0) :
    r = (r i / η i) • η := by
  funext j
  let v : Fin m → K := coordinate j - (η j/η i) • coordinate i
  have k : row η v=0 := by
    change row η (coordinate j-(η j/η i) • coordinate i)=0
    rw [map_sub,map_smul,row_coordinate,row_coordinate,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have h := kills v k
  change row r (coordinate j-(η j/η i) • coordinate i)=0 at h
  rw [map_sub,map_smul,row_coordinate,row_coordinate,smul_eq_mul] at h
  change r j = (r i / η i)*η j
  rw [sub_eq_zero.mp h]
  ring

/-- A copied prefix need not have ordinary order p−1 to satisfy all
three exact reflected row formulas. The only grade hypothesis is that
the copied grade-(p−4) space contains the kernel of η, and every true
next-grade original profile is exactly copied. -/
theorem terminalPairFold_three_reflected_lines
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (enough : 4≤p)
    (x z : Fin (n+1))
    (hx : nodes A (pairLast (n+1))=nodes A (pairIn x))
    (hz : nodes A (pairPenult (n+1))=nodes A (pairIn z))
    (copied : ∀ u∈treeSpace A (p-3),
      terminalPairCopy x z (prefixRestrict (pairPrefixBound (n+1)) u)=u)
    (η : Fin (n+1) → K) (nz : η (Fin.last n)≠0)
    (pay : ∀ v, row η v=0 → terminalPairCopy x z v∈treeSpace A (p-4))
    (k : ℕ) (hk : k≤2) :
    let B := pairPrefix A
    let w := terminalPairFold x z b
    let j := Fin.last n
    reflectedStageRow B w k =
      (-(w j*(reflectedClock B j)^(k+1))/η j) • η := by
  let B := pairPrefix A
  let w := terminalPairFold x z b
  let j : Fin (n+1) := Fin.last n
  have result : reflectedStageRow B w k = ((reflectedStageRow B w k j)/η j) • η := by
    apply exact_row_on_one_kernel _ _ j nz
    intro v hv
    let u := terminalPairCopy x z v
    have lift : prefixRestrict (pairPrefixBound (n+1)) u=v := by
      funext i
      exact terminalPairCopy_left x z v i
    have hu : u∈treeSpace A (p-4) := pay v hv
    have au : A*ᵥu∈treeSpace A (p-3) :=
      treeSpace_mono A (by omega : p-4+1≤p-3) (mat_treeSpace A (p-4) hu)
    have tv : terminalPairCopy x z (B*ᵥv)=A*ᵥu := by
      have e := copied _ au
      rw [←prefix_mulVec strict (pairPrefixBound (n+1)),lift] at e
      exact e
    have orig := mem_annih.mp (reflectedStageRow_annih ho (p-4) k (by omega)) u hu
    rw [reflectedStageRow_pair,mat_apply,←tv] at orig
    rw [reflectedStageRow_pair,mat_apply]
    simp only [reflectedProbe,pow_zero,mul_one] at orig ⊢
    change ((k+1:ℕ):K)*row (reflectedStageWeight B w k) (B*ᵥv) -
      row (reflectedStageWeight B w (k+1)) v = 0
    rw [←terminalPairFold_clocks strict x z hx hz b k,terminalPairFold_read,
      ←terminalPairFold_clocks strict x z hx hz b (k+1),terminalPairFold_read]
    exact orig
  have tail (i : Fin (n+1)) (hi : j < i) : reflectedStageWeight B w k i=0 :=
    False.elim (not_lt_of_ge (Fin.le_last i) hi)
  have action : (Bᵀ*ᵥreflectedStageWeight B w k) j=0 :=
    transpose_tail_zero (prefix_strict_lower strict (pairPrefixBound _)) tail le_rfl
  have atEnd : reflectedStageRow B w k j=-(w j*(reflectedClock B j)^(k+1)) := by
    simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,action,smul_zero,zero_sub,
      reflectedStageWeight]
  change reflectedStageRow B w k = (-(w j*(reflectedClock B j)^(k+1))/η j) • η
  rw [result,atEnd]

#print axioms exact_row_on_one_kernel
#print axioms terminalPairFold_three_reflected_lines

end
end RKResearch.Certified.Graded.Reverse
