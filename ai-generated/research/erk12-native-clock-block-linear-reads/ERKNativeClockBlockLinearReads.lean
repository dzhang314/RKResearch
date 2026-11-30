module
public import ERKNativeBlockMatchClockStep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical

variable {K : Type*} [Field K] {s : ℕ}
variable {c : Fin s→K} {U : Submodule K (Fin s→K)} {a : K} {n : ℕ}

theorem blockMatch_add_read {v w : Fin s→K}
    (hv : blockMatch c v U a n) (hw : blockMatch c w U a n) :
    blockMatch c (v+w) U a n := by
  obtain ⟨u,hu,vu⟩ := hv
  obtain ⟨t,ht,wt⟩ := hw
  exact ⟨u+t,U.add_mem hu ht,fun i hi ha=>by simp only [Pi.add_apply,vu i hi ha,wt i hi ha]⟩

theorem blockMatch_sub_read {v w : Fin s→K}
    (hv : blockMatch c v U a n) (hw : blockMatch c w U a n) :
    blockMatch c (v-w) U a n := by
  obtain ⟨u,hu,vu⟩ := hv
  obtain ⟨t,ht,wt⟩ := hw
  exact ⟨u-t,U.sub_mem hu ht,fun i hi ha=>by simp only [Pi.sub_apply,vu i hi ha,wt i hi ha]⟩

theorem blockMatch_smul_read (k : K) {v : Fin s→K}
    (hv : blockMatch c v U a n) : blockMatch c (k • v) U a n := by
  obtain ⟨u,hu,vu⟩ := hv
  exact ⟨k • u,U.smul_mem k hu,fun i hi ha=>by simp only [Pi.smul_apply,vu i hi ha]⟩

theorem blockMatch_read_congr {v w : Fin s→K}
    (agree : ∀ i : Fin s,i.val<n → c i=a → v i=w i) :
    blockMatch c v U a n ↔ blockMatch c w U a n := by
  constructor
  · rintro ⟨u,hu,rep⟩
    exact ⟨u,hu,fun i hi ha=>(rep i hi ha).trans (agree i hi ha)⟩
  · rintro ⟨u,hu,rep⟩
    exact ⟨u,hu,fun i hi ha=>(rep i hi ha).trans (agree i hi ha).symm⟩

theorem blockMatch_zero_read : blockMatch c (0:Fin s→K) U a n :=
  ⟨0,U.zero_mem,fun _ _ _=>rfl⟩

theorem blockMatch_nonzero_smul_read {v : Fin s→K} {k : K} (kn : k≠0) :
    blockMatch c (k • v) U a n ↔ blockMatch c v U a n := by
  constructor
  · intro h
    have back := blockMatch_smul_read k⁻¹ h
    rw [smul_smul,inv_mul_cancel₀ kn,one_smul] at back
    exact back
  · exact blockMatch_smul_read k

theorem blockMatch_two_feature_read_with_tie
    {w : Fin s→K} {z : K}
    (tie : blockMatch c (1-z • w) U a n) (head : ¬blockMatch c w U a n)
    (p q : K) :
    blockMatch c (p • (1:Fin s→K)+q • w) U a n ↔ p*z+q=0 := by
  let v := p • (1:Fin s→K)+q • w
  have hsub : v-p • (1-z • w)=(p*z+q) • w := by
    funext i
    simp only [v,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    ring
  constructor
  · intro h
    have hm := blockMatch_sub_read h (blockMatch_smul_read p tie)
    change blockMatch c (v-p • (1-z • w)) U a n at hm
    rw [hsub] at hm
    by_contra ne
    exact head ((blockMatch_nonzero_smul_read ne).mp hm)
  · intro zeros
    have e : v=p • (1-z • w) := by
      exact sub_eq_zero.mp (by rw [hsub,zeros,zero_smul])
    change blockMatch c v U a n
    rw [e]
    exact blockMatch_smul_read p tie

/-- Once a nonzero head tie is detected, if it subsequently
fails then the two current numerical coefficients are genuinely
independent. Monotonicity is on the literal mask, not on spaces
from two reconstructed methods. -/
theorem first_tie_failure_forces_independent_read
    {w : Fin s→K} {z : K} {n₀ m : ℕ} (le : n₀≤m)
    (tie : blockMatch c (1-z • w) U a n₀) (head : ¬blockMatch c w U a n₀)
    (fail : ¬blockMatch c (1-z • w) U a m) :
    ∀ p q : K,blockMatch c (p • (1:Fin s→K)+q • w) U a m → p=0 ∧ q=0 := by
  intro p q reads
  have coef := (blockMatch_two_feature_read_with_tie tie head p q).mp
    (blockMatch_of_earlier_prefix le reads)
  have e : p • (1:Fin s→K)+q • w=p • (1-z • w) := by
    have qe : q=-(p*z) := by linear_combination coef
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,qe]
    ring
  rw [e] at reads
  have p0 : p=0 := by
    by_contra nonzero
    exact fail ((blockMatch_nonzero_smul_read nonzero).mp reads)
  exact ⟨p0,(by simpa only [p0,zero_mul,zero_add] using coef)⟩

#print axioms blockMatch_two_feature_read_with_tie
#print axioms first_tie_failure_forces_independent_read

end RKCert.Endpoint
end
