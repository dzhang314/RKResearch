module

public import RKCert.ReviewedNative.EndpointAdjoint
public import ERKActualLowReverseBands

@[expose] public section

/-! # A nonzero-marker remainder does not change the original last living row -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual quartic weighted head is silent on the last living
row and its whole physical tail. No singleton versus multiclock
description of the quadratic seed is needed. -/
theorem actual_quartic_silent_on_last_living_tail
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (aligned : firstSeed A b=0) (room : 15≤finrank K (treeSpace A 7))
    {l : Fin 18} (last : LastActive b l)
    {w : Fin 18→K} (quartic : w∈zeroSpace A 4) :
    ∀ j,l≤j → b j*w j=0 := by
  have band := actual_low_reverse_band_of_grade_seven_room strict ho aligned room
  have paid := weighted_quartic_mem_actual_low_third ho band quartic
  exact mem_tailZero.mp (last.back_tail strict aligned 3 paid)

/-- An actual unit-normalized marker with a raw correction and
any multiple of the genuine quartic head identifies the last
living stage. No assumption is made that its head coefficient
is nonzero, shares a polynomial root, or has prescribed degree. -/
theorem actual_literal_marker_eq_last_living
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (aligned : firstSeed A b=0) (room : 15≤finrank K (treeSpace A 7))
    {l t : Fin 18} (last : LastActive b l)
    {u w : Fin 18→K} (raw : u∈(diag b).ker) (quartic : w∈zeroSpace A 4)
    (P Q : K→K) (unitModel : P 1=1)
    (marker : ∀ i,P (nodes A i)=coordinate (K:=K) t i+u i+Q (nodes A i)*w i) :
    t=l := by
  classical
  have bu := congrFun (LinearMap.mem_ker.mp raw) l
  change b l*u l=0 at bu
  have uz := (mul_eq_zero.mp bu).resolve_left last.live
  have bw := actual_quartic_silent_on_last_living_tail strict ho aligned room last quartic l le_rfl
  have wz := (mul_eq_zero.mp bw).resolve_left last.live
  have e := marker l
  rw [last.node_eq_one strict aligned,unitModel,uz,wz,mul_zero,add_zero,add_zero] at e
  by_contra off
  have cl : coordinate (K:=K) t l=0 := by
    simp [coordinate,Pi.single_apply,off,Ne.symm off]
  rw [cl] at e
  exact one_ne_zero e

/-- The physical last-living conclusion is independent of any
separate lower floor used to rule out trailing zero-weight stages. -/
theorem actual_literal_marker_is_last_active
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (aligned : firstSeed A b=0) (room : 15≤finrank K (treeSpace A 7))
    {t : Fin 18}
    {u w : Fin 18→K} (raw : u∈(diag b).ker) (quartic : w∈zeroSpace A 4)
    (P Q : K→K) (unitModel : P 1=1)
    (marker : ∀ i,P (nodes A i)=coordinate (K:=K) t i+u i+Q (nodes A i)*w i) :
    LastActive b t := by
  obtain ⟨l,last⟩ := exists_lastActive ho (by decide)
  have e := actual_literal_marker_eq_last_living strict ho aligned room last raw quartic
    P Q unitModel marker
  simpa only [e] using last

#print axioms actual_quartic_silent_on_last_living_tail
#print axioms actual_literal_marker_eq_last_living
#print axioms actual_literal_marker_is_last_active

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
