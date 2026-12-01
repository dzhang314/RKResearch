module
public import ERK12WidthEighteenMinimumLiteralRawEightFourthLastRatios
public import ERK12WidthEighteenMinimumLiteralRawEightStepThreeRankOne
public import ERK12RawEightTwoFreshNoStepTwoScalar

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Actual two-fresh-block exit when the original primitive step
two is entirely supported on the allowed coordinates. The
complete x-pool is inside 13–16, the complete z-pool starts at
14 and contains r. They are distinct off-unit pools with nonzero
signed ordinary weights. This theorem pays the normalized scalar
premises directly on the original tableau, but does not assert
the chronology that supplies them. -/
theorem actual_minimum_literal_raw_eight_two_fresh_no_step_two_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (contain : primitiveBack A b 2≤minimumLiteralAllowedDual A b)
    {x z : K} (different : x≠z) (xOff : x≠1) (zOff : z≠1)
    (xTail : originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail)
    (zTail : originalAllowedClockPool A b z⊆originalRawEightOffTerminalTail)
    (rIn : literalRawEightFourthLast18∈originalAllowedClockPool A b z)
    (xB : originalAllowedBlockMass A b x b≠0) (zB : originalAllowedBlockMass A b z b≠0) :
    False := by
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let y := reflectedClock A
  let a : K := 1-x
  let β (i : Fin 18) := rawEightNormalizedBlockTap A b x i
  let γ (i : Fin 18) := rawEightNormalizedBlockTap A b z i
  let ρ (i : Fin 18) := rawEightFourthLastRatio A b z i
  let h := quadraticSeed A b
  let g := rawEightG A b
  let H (i : Fin 18) := rawEightNormalizedTailRow A b h i
  let G (i : Fin 18) := rawEightNormalizedTailRow A b g i
  let Bx := originalAllowedBlockMass A b x b
  let Bz := originalAllowedBlockMass A b z b
  let R := reflectedStageRow A b 3
  let Krow := rawEightK A b
  let J := rawEightJ A b
  have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have prot := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
  have rowReads := original_raw_eight_four_tail_reads strict prot.terminal prot.terminalH
  obtain ⟨_,_,_,_,live⟩ :=
    actual_minimum_literal_entirely_raw_eight_timing_band strict ho f6 last axis raw eight
  obtain ⟨_,_,off⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have literalDenom (i : Fin 18) (atEnd : (14:ℕ) ≤ i.val) (notLast : i≠Fin.last 17) : b i*y i≠0 := by
    have nonzero := live i atEnd
    have prior : i≠t := fun eq=>notLast (eq.trans prot.lastPhysical)
    exact mul_ne_zero nonzero (sub_ne_zero.mpr (off i prior nonzero).1.symm)
  have r0 : b r*y r≠0 := literalDenom r (by decide) (by decide)
  have q0 : b q*y q≠0 := literalDenom q (by decide) (by decide)
  have p0 : b p*y p≠0 := literalDenom p (by decide) (by decide)
  have yR : y r=1-z := by
    change (1:K)-nodes A r=1-z
    rw [(mem_originalAllowedClockPool.mp rIn).2]
  have zSmall : originalAllowedClockPool A b z⊆originalRawEightFourNonunitTail :=
    zTail.trans (Finset.subset_insert _ _)
  have γr : γ r=0 := raw_eight_normalized_tap_zero_of_actual_zero
    (original_raw_eight_fourthlast_tap_zero strict zTail)
  have gp : G p=0 := by
    change g p/(b p*y p)=0
    rw [show g p=0 from rowReads.penG,zero_div]
  have hp : H p≠0 := div_ne_zero prot.penHLive p0
  have gEnd : g (Fin.last 17)=0 := mat_transpose_last strict h
  have stable := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have quiet (c : K) {w : Fin 18→K} (paid : w∈primitiveBack A b 2) :
      originalAllowedBlockMass A b c w=0 :=
    original_allowed_dual_block_mass_zero stable c (contain paid)
  obtain ⟨hTwo,gTwo,_,_,kThree⟩ := original_raw_eight_four_tail_flag_payment (A:=A) (b:=b)
  have jTwo := original_raw_eight_cubic_step_two A b
  have hX := quiet x hTwo
  have hZ := quiet z hTwo
  have gX := quiet x gTwo
  have gZ := quiet z gTwo
  have jX := quiet x jTwo
  have jZ := quiet z jTwo
  have pivot : originalAllowedBlockMass A b z Krow≠0 := by
    intro kz
    exact original_raw_eight_fourthlast_block_compensation_false rowReads zTail rIn zOff zB
      prot.penHLive gZ jZ kz
  have relH : H r=-(ρ q*H q)-ρ p*H p :=
    original_raw_eight_fourthlast_zero_block_row_relation zTail rIn r0 q0 p0 h hZ
  have relG : G r=-(ρ q*G q) := by
    have rel : G r=-(ρ q*G q)-ρ p*G p :=
      original_raw_eight_fourthlast_zero_block_row_relation zTail rIn r0 q0 p0 g gZ
    rwa [gp,mul_zero,sub_zero] at rel
  have βH : β r*H r+β q*H q+β p*H p=0 := by
    have pay : originalAllowedBlockMass A b x g/Bx=β r*H r+β q*H q+β p*H p :=
      original_raw_eight_normalized_transpose_mass strict xTail xB r0 q0 p0 h prot.terminalH
    rw [gX,zero_div] at pay
    exact pay.symm
  have γH : γ q*H q+γ p*H p=0 := by
    have pay : originalAllowedBlockMass A b z g/Bz=γ r*H r+γ q*H q+γ p*H p :=
      original_raw_eight_normalized_transpose_mass strict zSmall zB r0 q0 p0 h prot.terminalH
    rw [gZ,zero_div,γr,zero_mul,zero_add] at pay
    exact pay.symm
  have Kx : originalAllowedBlockMass A b x Krow/Bx=β r*G r+β q*G q := by
    have pay : originalAllowedBlockMass A b x Krow/Bx=β r*G r+β q*G q+β p*G p :=
      original_raw_eight_normalized_transpose_mass strict xTail xB r0 q0 p0 g gEnd
    rwa [gp,mul_zero,add_zero] at pay
  have Kz : originalAllowedBlockMass A b z Krow/Bz=γ q*G q := by
    have pay : originalAllowedBlockMass A b z Krow/Bz=γ r*G r+γ q*G q+γ p*G p :=
      original_raw_eight_normalized_transpose_mass strict zSmall zB r0 q0 p0 g gEnd
    rwa [γr,gp,zero_mul,mul_zero,zero_add,add_zero] at pay
  have β2 : 2*(β r+β q+β p)=a^2 := by
    have pay : originalAllowedBlockMass A b x h/Bx=2*(β r+β q+β p)-a^2 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_zero,mul_one] using
        original_raw_eight_normalized_reflected_seed_mass strict xTail xB prot.terminal 0
    rw [hX,zero_div] at pay
    exact sub_eq_zero.mp pay.symm
  have γ2 : 2*(γ q+γ p)=(y r)^2 := by
    have pay : originalAllowedBlockMass A b z h/Bz=2*(γ r+γ q+γ p)-(1-z)^2 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_zero,mul_one] using
        original_raw_eight_normalized_reflected_seed_mass strict zSmall zB prot.terminal 0
    rw [hZ,zero_div,γr,zero_add,←yR] at pay
    exact sub_eq_zero.mp pay.symm
  have β3 : 3*(β r*y r+β q*y q+β p*y p)=a^3 := by
    have pay : originalAllowedBlockMass A b x J/Bx=3*(β r*y r+β q*y q+β p*y p)-a^3 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using
        original_raw_eight_normalized_reflected_seed_mass strict xTail xB prot.terminal 1
    rw [jX,zero_div] at pay
    exact sub_eq_zero.mp pay.symm
  have γ3 : 3*(γ q*y q+γ p*y p)=(y r)^3 := by
    have pay : originalAllowedBlockMass A b z J/Bz=
        3*(γ r*y r+γ q*y q+γ p*y p)-(1-z)^3 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using
        original_raw_eight_normalized_reflected_seed_mass strict zSmall zB prot.terminal 1
    rw [jZ,zero_div,γr,zero_mul,zero_add,←yR] at pay
    exact sub_eq_zero.mp pay.symm
  have quartX : originalAllowedBlockMass A b x R/Bx=
      4*(β r*(y r)^2+β q*(y q)^2+β p*(y p)^2)-a^4 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using
      original_raw_eight_normalized_reflected_seed_mass strict xTail xB prot.terminal 2
  have quartZ : originalAllowedBlockMass A b z R/Bz=
      4*(γ q*(y q)^2+γ p*(y p)^2)-(y r)^4 := by
    have pay : originalAllowedBlockMass A b z R/Bz=
        4*(γ r*(y r)^2+γ q*(y q)^2+γ p*(y p)^2)-(1-z)^4 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using
        original_raw_eight_normalized_reflected_seed_mass strict zSmall zB prot.terminal 2
    rwa [γr,zero_mul,zero_add,←yR] at pay
  have rank := actual_minimum_literal_raw_eight_step_three_mass_rank_one strict ho f6 last axis raw eight
    kThree (original_raw_eight_quartic_step_three A b) pivot x
  have normRank : (originalAllowedBlockMass A b z Krow/Bz)*(originalAllowedBlockMass A b x R/Bx)=
      (originalAllowedBlockMass A b x Krow/Bx)*(originalAllowedBlockMass A b z R/Bz) := by
    rw [div_mul_div_comm,div_mul_div_comm,rank,mul_comm Bz Bx]
  rw [Kz,quartX,Kx,quartZ] at normRank
  have a0 : a≠0 := sub_ne_zero.mpr xOff.symm
  have scalarPivot : γ q*G q≠0 := by
    rw [←Kz]
    exact div_ne_zero pivot zB
  have same := raw_eight_no_step_two_scalar_forces_same_clock
    a (y r) (y q) (y p) (β r) (β q) (β p) (γ q) (γ p) (ρ q) (ρ p)
    (H r) (H q) (H p) (G r) (G q)
    a0 hp scalarPivot
    (raw_eight_fourthlast_ratio_selected_clock rIn q) (raw_eight_fourthlast_ratio_selected_clock rIn p)
    relH relG βH γH β2 β3 γ2 γ3 normRank
  rw [yR] at same
  exact different (by simpa only [a,sub_sub_cancel] using congrArg (fun w : K=>1-w) same)

#print axioms actual_minimum_literal_raw_eight_two_fresh_no_step_two_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
