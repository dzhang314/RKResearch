module

public import RKCert.ReviewedNative.GradedSeparatorSupport
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded
open RKResearch

variable {I R : Type*} [Fintype I] [CommRing R]
variable {A : Matrix I I R} {b : I → R} {p : ℕ}

/-- The nonconstant-defect terms in a two-curve divided-difference
determinant are pure in grade six. The polynomial columns are kept
abstract, so neither their coefficients nor the actual tree basis
need to be expanded in this grade argument. -/
theorem two_curve_separator_trace_pure (o : HasOrder p A b) (enough : 5≤p)
    (d u₀ v₀ h₀ k₀ da dq : I→R) (B c f : R)
    (pure : d∈zeroSpace A 2) (um : u₀∈treeSpace A 3) (vm : v₀∈treeSpace A 2)
    (hm : h₀∈treeSpace A 2) (km : k₀∈treeSpace A 2)
    (dam : da∈treeSpace A 1) (dqm : dq∈treeSpace A 2) :
    ((u₀-d*da)*(k₀-c • d)-(v₀-d*dq-f • (d*d))*(h₀-B • d))-
      (u₀*k₀-v₀*h₀)∈zeroSpace A 6 := by
  let ux := u₀-d*da
  let vx := v₀-d*dq-f • (d*d)
  let uz := h₀-B • d
  let vz := k₀-c • d
  have dTree := zeroSpace_le_treeSpace A 2 pure
  have uTree : uz∈treeSpace A 2 := (treeSpace A 2).sub_mem hm ((treeSpace A 2).smul_mem _ dTree)
  have vTree : vz∈treeSpace A 2 := (treeSpace A 2).sub_mem km ((treeSpace A 2).smul_mem _ dTree)
  have D₁ : d*da∈zeroSpace A 3 :=
    zeroSpace_mul_treeSpace o (m:=2) (n:=1) (by omega) pure dam
  have D₂ : d*dq∈zeroSpace A 4 :=
    zeroSpace_mul_treeSpace o (m:=2) (n:=2) (by omega) pure dqm
  have Sq : d*d∈zeroSpace A 4 := zeroSpace_mul (m:=2) (n:=2) pure pure
  have uPure : ux-u₀∈zeroSpace A 3 := by
    rw [show ux-u₀=-(d*da) from by dsimp [ux]; ring]
    exact (zeroSpace A 3).neg_mem D₁
  have vPure : vx-v₀∈zeroSpace A 4 := by
    rw [show vx-v₀=-(d*dq)-f • (d*d) from by dsimp [vx]; ring]
    exact (zeroSpace A 4).sub_mem ((zeroSpace A 4).neg_mem D₂) ((zeroSpace A 4).smul_mem _ Sq)
  have hu : uz-h₀∈zeroSpace A 2 := by
    rw [show uz-h₀=-(B • d) from by dsimp [uz]; ring]
    exact (zeroSpace A 2).neg_mem ((zeroSpace A 2).smul_mem _ pure)
  have hv : vz-k₀∈zeroSpace A 2 := by
    rw [show vz-k₀=-(c • d) from by dsimp [vz]; ring]
    exact (zeroSpace A 2).neg_mem ((zeroSpace A 2).smul_mem _ pure)
  have p₁ : ux*vz-u₀*k₀∈zeroSpace A 5 :=
    product_difference_pure o (m:=3) (n:=2) (by omega) (by omega) um vTree uPure hv
  have p₂ : vx*uz-v₀*h₀∈zeroSpace A 6 :=
    product_difference_pure o (m:=4) (n:=2) (by omega) (by omega)
      (treeSpace_mono A (by decide : 2≤4) vm) uTree vPure hu
  change (ux*vz-vx*uz)-(u₀*k₀-v₀*h₀)∈zeroSpace A 6
  rw [show (ux*vz-vx*uz)-(u₀*k₀-v₀*h₀)=(ux*vz-u₀*k₀)-(vx*uz-v₀*h₀) from by ring]
  exact (zeroSpace A 6).sub_mem (zeroSpace_mono A (by decide) p₁) p₂

end RKResearch.Certified.Graded
