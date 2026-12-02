module

public import RKTwoHeadCubicQuarticPeels
public import RKCert.ReviewedNative.ForwardNodalGain
public import RKCert.ReviewedNative.GradedGrowth

@[expose] public section

/-! # Incoming and outgoing growth fix the actual low ranks -/
namespace RKResearch.Certified.Graded

open RKResearch Module RKCert.OneEscape
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {s p : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- In the actual minimum-sextic length-two flag the cubic has
rank two and the quartic is precisely the invariant core plus
the head. In particular the putative rank-three quartic already
fails the next/previous clock-stable growth requirements, without
any marker, raw count, or field ordering. -/
theorem actual_two_head_exact_cubic_quartic
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b) (paid : 8≤p)
    (strictGrowth : zeroSpace A 5<zeroSpace A 6)
    {U : Submodule K (Fin (s+1)→K)} {w : Fin (s+1)→K}
    (stable : U.map (diag (nodes A))≤U) (u3 : finrank K U=3)
    (five : zeroSpace A 5=chain (diag (nodes A)) U w 2)
    (six : zeroSpace A 6=chain (diag (nodes A)) U w 3) :
    finrank K (zeroSpace A 3)=2 ∧ finrank K (zeroSpace A 4)=4 ∧
      zeroSpace A 4=chain (diag (nodes A)) U w 1 := by
  let D := diag (nodes A)
  obtain ⟨cubic,quartic⟩ := two_head_cubic_quartic_peels strictGrowth stable five six
  change zeroSpace A 4≤chain D U w 1 at quartic
  have cap : finrank K (chain D U w 1)≤4 := by
    change finrank K (U⊔K∙((D^0) w) : Submodule K (Fin (s+1)→K))≤4
    rw [pow_zero,one_apply_eq_self]
    have plus := Submodule.finrank_add_le_finrank_add_finrank U (K∙w)
    have line : finrank K (K∙w)≤1 :=
      (finrank_span_le_card ({w}:Set (Fin (s+1)→K))).trans (by simp)
    omega
  have cap4 := (Submodule.finrank_mono quartic).trans cap
  have sep := explicit_coeff_separated strict ho (q:=4) paid
  have sep3 : PolySeparated A 3 := (PolySeparated.of_coeff sep).mono (by decide : 3≤4)
  have sep4 : PolySeparated A 4 := PolySeparated.of_coeff sep
  have low3 := zeroSpace_finrank strict ho (n:=2) (by omega)
  change 2≤finrank K (zeroSpace A 3) at low3
  have increase := Submodule.finrank_lt_finrank_of_lt
    (zeroSpace_strict_of_separation strict sep (j:=3) (by decide) (by decide))
  change finrank K (zeroSpace A 3)<finrank K (zeroSpace A 4) at increase
  have r4 : finrank K (zeroSpace A 4)=4 := by
    by_contra! short
    have notStable : ¬(zeroSpace A 3).map D≤zeroSpace A 3 := by
      intro cubicStable
      have cost := clock_invariant_outgoing (j:=3) strict sep3 le_rfl cubicStable
      change finrank K (zeroSpace A 3)+2≤finrank K (zeroSpace A 4) at cost
      omega
    let V := zeroSpace A 3⊔(zeroSpace A 3).map D
    have grow : zeroSpace A 3<V := by
      apply lt_of_le_of_ne le_sup_left
      intro equal
      exact notStable ((show (zeroSpace A 3).map D≤V from le_sup_right).trans equal.ge)
    have bigger := Submodule.finrank_lt_finrank_of_lt grow
    have toU : V≤U := sup_le cubic ((Submodule.map_mono cubic).trans stable)
    have toQuartic : V≤zeroSpace A 4 := by
      apply sup_le (zeroSpace_mono A (by decide : 3≤4))
      rintro _ ⟨v,hv,rfl⟩
      exact diag_zeroSpace A 3 hv
    have equal : V=zeroSpace A 4 := Submodule.eq_of_le_of_finrank_le toQuartic (by omega)
    have eqU : zeroSpace A 4=U := Submodule.eq_of_le_of_finrank_le
      (equal ▸ toU) (by omega)
    have stable4 : (zeroSpace A 4).map D≤zeroSpace A 4 := by rw [eqU]; exact stable
    have cost := clock_invariant_incoming (j:=3) strict sep4 stable4
    change finrank K (zeroSpace A 3)+2≤finrank K (zeroSpace A 4) at cost
    omega
  have r3 : finrank K (zeroSpace A 3)=2 := by
    by_contra! large
    have eq : zeroSpace A 3=U := Submodule.eq_of_le_of_finrank_le cubic (by omega)
    have cost := clock_invariant_outgoing (j:=3) strict sep3 eq.ge stable
    change finrank K U+2≤finrank K (zeroSpace A 4) at cost
    omega
  have form : zeroSpace A 4=chain D U w 1 :=
    Submodule.eq_of_le_of_finrank_le quartic (by omega)
  exact ⟨r3,r4,form⟩

#print axioms actual_two_head_exact_cubic_quartic

end
end RKResearch.Certified.Graded
end
