module

public import HeadOldModes
public import NativeCloneClocks

@[expose] public section

namespace ERKPhysical.HeadBasis
open ClockMesh NativeScalar FinalQuadratic ERKEndpoint ERKEndpoint.Reviewed
open RKResearch Cards Polynomial Finset ERK11CloneLagrange NativeOrdinary
open scoped Matrix
set_option maxRecDepth 9500
set_option maxHeartbeats 800000

def ModeBefore (n : Nat) : Prop :=
  ∀ t:Tree,t.order ≤ 5→∀ i:Fin 17,eligible i→i.val < n→
    incoming A i (toRK t)=clock i^t.order+amplitude t*oldH i

theorem originalMode : ModeBefore 14 := nativeBeforeClones

theorem native_small_profiles (n : Nat) (m : ModeBefore n)
    (t : Tree) (ht:t.order ≤ 5) (i:Fin 17) (ha:eligible i) (hn:i.val < n) :
    allProfile t i=clock i^(t.order-1) := by
  rw [allProfile,←profile_eq]
  apply ERK11HighInduction.profile_of_small
  intro s hs
  have e : s.order < 5 := by omega
  rw [m s (by omega) i ha hn,amplitude,lowAmplitude_small s e,mul_zero,zero_mul,add_zero]

theorem in_old_gate (r : Fin 2) (k : Fin (nOld r)) (e:k.val≠7) :
    eligible (atStage (activeAt k.val)) ∧ (atStage (activeAt k.val)).val < 14+r.val := by
  have hk := k.isLt
  unfold nOld at hk
  have h : activeAt k.val < 14+r.val := by
    unfold activeAt
    split <;> (try split) <;> omega
  have h17 : activeAt k.val < 17 := by omega
  simp only [atStage,Nat.mod_eq_of_lt h17,eligible]
  exact ⟨by unfold activeAt; split <;> (try split) <;> omega,h⟩

end ERKPhysical.HeadBasis
