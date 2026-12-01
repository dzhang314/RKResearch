module
public import ERK12WidthEighteenMinimumQuietUnitQuarticProfile
public import ERK12WidthEighteenMinimumPeerHActive
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If the actual uniform core consists of three raw axes, an
escaping quartic head cannot be h-silent on all living rows.
Otherwise its h-product would be supported on six distinct raw
clocks but would annihilate E5. The number of living unit peers
is deliberately unrestricted. -/
theorem actual_minimum_three_raw_axes_head_not_all_living_h_silent
    (strict : ∀ i k,i≤k→ A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (quiet : ∀ v∈U,∀i,quadraticSeed A b i*v i=0)
    (w4 : w∈zeroSpace A 4) (three : (minimumSilentRawSites A b).card=3)
    (dormant : ∀ i,b i≠0→quadraticSeed A b i*w i=0) :
    False := by
  let R := minimumActiveRawSites A b
  have census := actual_minimum_active_plus_silent_raw_count strict ho f6 F
  change R.card+(minimumSilentRawSites A b).card=9 at census
  have six : R.card=6 := by omega
  have good (i : Fin 18) (hi : i∈R) : minimumInternalH A b i≠0 := by
    obtain ⟨i0,bi,h⟩ := (mem_minimumActiveRawSites i).mp hi
    simpa [minimumInternalH,ghostRestrictRow,minimumInternalMaskWeights,i0,bi] using h
  have inj : Set.InjOn (nodes A) R := fun i hi j hj eq=>
    actual_minimum_quiet_raw_active_distinct strict ho F Head quiet (good i hi) (good j hj) eq
  have support (i : Fin 18) (off : i∉R) : diag (quadraticSeed A b) w i=0 := by
    rw [diag_apply]
    by_cases raw : b i=0
    · by_cases zero : i=0
      · have w0 : w 0=0 := origin_zeroSpace strict 4 w4
        rw [zero,w0,mul_zero]
      · have silent : quadraticSeed A b i=0 := by
          by_contra nz
          exact off ((mem_minimumActiveRawSites i).mpr ⟨zero,raw,nz⟩)
        rw [silent,zero_mul]
    · exact dormant i raw
  have z := actual_small_supported_nodal_covector_zero R (q:=5) six.le inj
    (actual_minimum_h_times_quartic_annihilates ho w4) support
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<R.card)
  have h := ((mem_minimumActiveRawSites i).mp hi).2.2
  have wNZ := actual_minimum_head_nonzero_on_internal_raw_active strict ho f6 F Head quiet (good i hi)
  exact mul_ne_zero h wNZ (by simpa only [diag_apply,Pi.zero_apply] using congrFun z i)

/-- A denominator-free two-row scalar test. Equal compensated
ordinary masses would force the h-weighted two first amplitudes
to cancel, for which the paid h quadratic would make the two
nonzero amplitudes equal. -/
theorem nonuniform_unit_repeat_mass
    (p q h k x y z a : K) (pn : p≠0) (hn : h≠0) (xn : x≠0)
    (xz : x≠z) (xy : x≠y)
    (m : p*(z-x)*x+q*(z-y)*y=0)
    (pair : h*(a-x)*x+k*(a-y)*y=0) :
    k*p*(z-x)-h*q*(z-y)≠0 := by
  intro zero
  have u : (p*(z-x))*(h*x+k*y)=0 := by linear_combination h*m+y*zero
  have e : h*x+k*y=0 := (mul_eq_zero.mp u).resolve_left (mul_ne_zero pn (sub_ne_zero.mpr (Ne.symm xz)))
  have d : (h*x)*(y-x)=0 := by linear_combination pair+(y-a)*e
  exact (mul_ne_zero (mul_ne_zero hn xn) (sub_ne_zero.mpr (Ne.symm xy))) d

#print axioms actual_minimum_three_raw_axes_head_not_all_living_h_silent
#print axioms nonuniform_unit_repeat_mass

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
