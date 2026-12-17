module

public import RKCert.ReviewedNative.SDIRKInterpolationLayer
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Paid head clocks in birth order

Index one nested family by its birth ordinal. Retaining old head
representatives needs only an initial-segment inclusion, even when
the numerical clocks grow in both directions.
-/

namespace RKResearch.Certified.SDIRKHeadGrid

open SDIRKInterpolationLayer

variable {R : Type*} [CommRing R]

/-- All initial head grids through order `v` use the same clock labels.
Only head-head differences are required to be units. -/
structure PaidHeadGrid (R : Type*) [CommRing R] (v : ℕ) where
  clock : ℕ → R
  separated : ∀ (i j : Fin (v+1)), i<j → IsUnit (clock j.val - clock i.val)

theorem PaidHeadGrid.separated_of_le {p v : ℕ} (G : PaidHeadGrid R v) (cap : p≤v)
    (i j : Fin (p+1)) (lt : i<j) : IsUnit (G.clock j.val-G.clock i.val) :=
  G.separated (i.castLE (Nat.succ_le_succ cap)) (j.castLE (Nat.succ_le_succ cap)) lt

/-- The original labels in their usual order. -/
def ordinary {v : ℕ} (paid : IsUnit (v.factorial : R)) : PaidHeadGrid R v :=
  ⟨fun i => i,grid_separated paid le_rfl⟩

/-- Half of a centered physical clock. In birth order this is
`0,1,−1,2,−2,…` for both target parities. -/
def centeredIndex (i : ℕ) : ℤ :=
  if i%2=0 then -((i/2 : ℕ) : ℤ) else ((i/2 : ℕ) : ℤ)+1

/-- A length-`t+1` prefix is precisely the centered interval of indices,
not merely a same-size subset. -/
theorem centeredIndex_range_iff (t : ℕ) (z : ℤ) :
    (∃ i : Fin (t+1), centeredIndex i.val=z) ↔
      -((t/2 : ℕ) : ℤ)≤z ∧ z≤(((t+1)/2 : ℕ) : ℤ) := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    unfold centeredIndex
    split <;> omega
  · rintro ⟨lo,hi⟩
    by_cases nonpos : z≤0
    · let k := (-z).toNat
      have hk : (k : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨2*k,by omega⟩,?_⟩
      change centeredIndex (2*k)=z
      unfold centeredIndex
      rw [ite_eq_left (by omega)]
      omega
    · let k := (z-1).toNat
      have hk : (k : ℤ) = z-1 := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨2*k+1,by omega⟩,?_⟩
      change centeredIndex (2*k+1)=z
      unfold centeredIndex
      rw [ite_eq_right (by omega)]
      omega

/-- The numerical reordering leaves every centered head label distinct. -/
theorem centeredIndex_injective : Function.Injective centeredIndex := by
  intro i j h
  unfold centeredIndex at h
  split at h <;> split at h <;> omega

def centeredClock (i : ℕ) : R := ((2*centeredIndex i : ℤ) : R)

/-- The exact numerical set in the written centered construction:
`{2j : −n ≤ j ≤ n+eps}`, including both endpoint births. -/
theorem centeredClock_range_iff {n eps : ℕ} (parity : eps≤1) (z : R) :
    (∃ i : Fin (2*n+eps+1), centeredClock i.val=z) ↔
      ∃ j : ℤ, -(n : ℤ)≤j ∧ j≤((n+eps : ℕ) : ℤ) ∧ ((2*j : ℤ) : R)=z := by
  have left : (2*n+eps)/2=n := by omega
  have right : (2*n+eps+1)/2=n+eps := by omega
  constructor
  · rintro ⟨i,rfl⟩
    have bounds := (centeredIndex_range_iff (2*n+eps) _).mp ⟨i,rfl⟩
    rw [left,right] at bounds
    exact ⟨_,bounds.1,bounds.2,rfl⟩
  · rintro ⟨j,lo,hi,rfl⟩
    obtain ⟨i,e⟩ := (centeredIndex_range_iff (2*n+eps) j).mpr
      (by rw [left,right]; exact ⟨lo,hi⟩)
    exact ⟨i,by rw [centeredClock,e]⟩

/-- Pay `2` and the absolute difference of the half-indices separately;
the full physical difference need not be at most the order. -/
def centered {v : ℕ} (paid : IsUnit (v.factorial : R)) (two : 2≤v) :
    PaidHeadGrid R v where
  clock := centeredClock
  separated i j lt := by
    let d := centeredIndex j.val-centeredIndex i.val
    have nz : d ≠ 0 := by
      intro z
      exact (ne_of_lt lt) (Fin.ext (centeredIndex_injective (sub_eq_zero.mp z).symm))
    have ci := (centeredIndex_range_iff v _).mp ⟨i,rfl⟩
    have cj := (centeredIndex_range_iff v _).mp ⟨j,rfl⟩
    have bound : d.natAbs≤v := by dsimp [d]; omega
    have unit : IsUnit (d.natAbs : R) :=
      isUnit_nat_of_factorial paid (Int.natAbs_pos.mpr nz) bound
    have ud : IsUnit (d : R) := by
      by_cases nonneg : 0≤d
      · rw [← Int.natAbs_of_nonneg nonneg,Int.cast_natCast]
        exact unit
      · have negEq : d = -((d.natAbs : ℕ) : ℤ) := by omega
        rw [negEq,Int.cast_neg,Int.cast_natCast]
        exact unit.neg
    have eq : centeredClock (R:=R) j.val-centeredClock i.val = (2 : R)*(d : R) := by
      simp only [centeredClock,d,Int.cast_mul,Int.cast_two,Int.cast_sub]
      ring
    rw [eq]
    exact (isUnit_nat_of_factorial paid (by decide : 0 < 2) two).mul ud

/-- In particular, a physical pin may also be a head label. It does not
enter the head Vandermonde a second time. -/
theorem centeredClock_even (i : ℕ) : centeredClock (R:=R) (2*i) = -((2 : R)*(i : R)) := by
  unfold centeredClock centeredIndex
  rw [ite_eq_left (by omega),show 2*i/2=i by omega]
  push_cast
  ring

theorem centeredClock_map {S : Type*} [CommRing S] (f : R →+* S) (i : ℕ) :
    f (centeredClock (R:=R) i) = centeredClock (R:=S) i := by
  simp only [centeredClock,map_intCast]

section Quadrature

variable {η ι : Type*} [Fintype η] [Fintype ι] {p : ℕ}

/-- Adjust only the head weights, keeping the pin weights literally one.
The label permutation is independent of physical head/pin placement. -/
noncomputable def weights (x : Fin (p+1) → R) (labels : η ≃ Fin (p+1))
    (pinClock : ι → R) (target : Fin (p+1) → R) : η ⊕ ι → R :=
  Sum.elim
    (cardinalRead x (fun k => target k-∑ i : ι, pinClock i^k.val) ∘ labels)
    (fun _ => 1)

/-- The single head-only solve supplies every prescribed moment; no
cross head/pin separation, sign, or invertibility of a head weight
is assumed. -/
theorem weights_moment (x : Fin (p+1) → R) (labels : η ≃ Fin (p+1))
    (sep : ∀ i j, i<j → IsUnit (x j-x i)) (pinClock : ι → R)
    (target : Fin (p+1) → R) (k : Fin (p+1)) :
    (∑ i : η ⊕ ι, weights x labels pinClock target i *
      Sum.elim (x ∘ labels) pinClock i ^ k.val) = target k := by
  let rhs : Fin (p+1) → R := fun j => target j-∑ i : ι, pinClock i^j.val
  let w := cardinalRead x rhs
  have head := Fintype.sum_equiv labels
    (fun i : η => w (labels i)*x (labels i)^k.val)
    (fun i => w i*x i^k.val) (fun _ => rfl)
  rw [Fintype.sum_sum_type]
  change (∑ i : η, w (labels i)*x (labels i)^k.val) +
    (∑ i : ι, (1 : R)*pinClock i^k.val) = _
  rw [head,cardinalRead_moment x rhs sep k]
  simp only [one_mul,rhs,sub_add_cancel]

end Quadrature

end RKResearch.Certified.SDIRKHeadGrid
