module
public import ERK12WidthEighteenMinimumLiteralRawEightThirdOldTransport
public import ERK12WidthEighteenMinimumLiteralRawEightCut12ThirdOldPool
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def originalRawEightEarlySlots : Finset (Fin 18) :=
  Finset.Iic literalRawEightSixthLast18

def originalRawEightEarlyTapNumerator (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) (w : Fin 18→K) : K :=
  ∑ i∈originalRawEightEarlySlots,originalAllowedBlockTap A b x i*w i

abbrev rawEightEarlierCompensator (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) (w : Fin 18→K) : K :=
  originalRawEightEarlyTapNumerator A b x w/originalAllowedBlockMass A b x b

theorem original_allowed_block_tap_at_origin_zero
    (strict : ∀ i j,i≤j → A i j=0) (x : K) :
    originalAllowedBlockTap A b x 0=0 :=
  original_allowed_block_tap_zero_before strict (fun _ _=>Fin.zero_le _)

/-- For an earlier whole block, the tap begins strictly after its
true earliest allowed member, not after a chosen observed row. -/
theorem original_allowed_block_tap_before_actual_min_zero
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (seen : (originalAllowedClockPool A b x).Nonempty)
    {i : Fin 18} (early : i≤(originalAllowedClockPool A b x).min' seen) :
    originalAllowedBlockTap A b x i=0 := by
  apply original_allowed_block_tap_zero_before strict
  intro j hj
  exact early.trans (Finset.min'_le _ _ hj)

/-- Exact earlier-block transpose mass. Before physical s=13,
keep the whole unrestricted prefix contribution through 12.
Only the truly stated terminal input is erased. -/
theorem original_raw_eight_earlier_transpose_mass
    (x : K) (w : Fin 18→K) (terminal : w (Fin.last 17)=0) :
    originalAllowedBlockMass A b x (mat A.transpose w)=
      originalRawEightEarlyTapNumerator A b x w+
      originalAllowedBlockTap A b x literalRawEightFifthLast18*w literalRawEightFifthLast18+
      originalAllowedBlockTap A b x literalRawEightFourthLast18*w literalRawEightFourthLast18+
      originalAllowedBlockTap A b x literalRawEightThirdLast18*w literalRawEightThirdLast18+
      originalAllowedBlockTap A b x penultimate18*w penultimate18 := by
  classical
  let s := literalRawEightFifthLast18
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let P := originalRawEightEarlySlots
  let T : Finset (Fin 18) := {s,r,q,p}
  let v := originalAllowedBlockTap A b x
  have separate : Disjoint P T := by
    apply Finset.disjoint_left.mpr
    intro i ip it
    have withinFin : i ≤ literalRawEightSixthLast18 :=
      Finset.mem_Iic.mp (show i∈Finset.Iic literalRawEightSixthLast18 from ip)
    have within : i.val≤12 := withinFin
    change i∈({s,r,q,p} : Finset (Fin 18)) at it
    simp only [Finset.mem_insert,Finset.mem_singleton] at it
    have high : (13:ℕ) ≤ i.val := by
      rcases it with e|e|e|e <;> (rw [e] <;> decide)
    omega
  have outside (i : Fin 18) (_ : i∈Finset.univ) (absent : i∉P∪T) : w i*v i=0 := by
    have np : i∉P := fun hi=>absent (Finset.mem_union.mpr (Or.inl hi))
    have nt : i∉T := fun hi=>absent (Finset.mem_union.mpr (Or.inr hi))
    have lo : 12 < i.val := by
      by_contra! pre
      exact np (Finset.mem_Iic.mpr (show i.val≤12 from pre))
    have n13 : i.val≠13 := fun e=>nt (by have e' : i=s := Fin.ext e; simp [T,e'])
    have n14 : i.val≠14 := fun e=>nt (by have e' : i=r := Fin.ext e; simp [T,e'])
    have n15 : i.val≠15 := fun e=>nt (by have e' : i=q := Fin.ext e; simp [T,e'])
    have n16 : i.val≠16 := fun e=>nt (by have e' : i=p := Fin.ext e; simp [T,e'])
    have endrow : i=Fin.last 17 := Fin.ext (by
      change i.val=17
      have := i.isLt
      omega)
    rw [endrow,terminal,zero_mul]
  rw [original_allowed_block_transpose_mass_eq_tap]
  change (∑ i : Fin 18,w i*v i)=_
  calc
    _=∑ i∈P∪T,w i*v i := (Finset.sum_subset (Finset.subset_univ _) outside).symm
    _=(∑ i∈P,w i*v i)+∑ i∈T,w i*v i := Finset.sum_union separate
    _=_ := by
      have first : (∑ i∈P,w i*v i)=originalRawEightEarlyTapNumerator A b x w := by
        unfold originalRawEightEarlyTapNumerator
        exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
      rw [first]
      change originalRawEightEarlyTapNumerator A b x w+(∑ i∈({s,r,q,p}:Finset (Fin 18)),w i*v i)=_
      rw [Finset.sum_insert (by decide : s∉({r,q,p}:Finset (Fin 18))),
        Finset.sum_insert (by decide : r∉({q,p}:Finset (Fin 18))),
        Finset.sum_pair (by decide : q≠p)]
      change originalRawEightEarlyTapNumerator A b x w+(w s*v s+(w r*v r+(w q*v q+w p*v p)))=
        originalRawEightEarlyTapNumerator A b x w+v s*w s+v r*w r+v q*w q+v p*w p
      ring

theorem original_raw_eight_earlier_normalized_transpose_mass
    (x : K)
    (s0 : b literalRawEightFifthLast18*reflectedClock A literalRawEightFifthLast18≠0)
    (r0 : b literalRawEightFourthLast18*reflectedClock A literalRawEightFourthLast18≠0)
    (q0 : b literalRawEightThirdLast18*reflectedClock A literalRawEightThirdLast18≠0)
    (p0 : b penultimate18*reflectedClock A penultimate18≠0)
    (w : Fin 18→K) (terminal : w (Fin.last 17)=0) :
    originalAllowedBlockMass A b x (mat A.transpose w)/originalAllowedBlockMass A b x b=
      rawEightEarlierCompensator A b x w+
      rawEightNormalizedBlockTap A b x literalRawEightFifthLast18*
        rawEightNormalizedTailRow A b w literalRawEightFifthLast18+
      rawEightNormalizedBlockTap A b x literalRawEightFourthLast18*
        rawEightNormalizedTailRow A b w literalRawEightFourthLast18+
      rawEightNormalizedBlockTap A b x literalRawEightThirdLast18*
        rawEightNormalizedTailRow A b w literalRawEightThirdLast18+
      rawEightNormalizedBlockTap A b x penultimate18*rawEightNormalizedTailRow A b w penultimate18 := by
  rw [original_raw_eight_earlier_transpose_mass x w terminal]
  unfold rawEightNormalizedBlockTap rawEightNormalizedTailRow
  rw [original_raw_eight_paid_ratio_factor _ _ _ _ s0,original_raw_eight_paid_ratio_factor _ _ _ _ r0,
    original_raw_eight_paid_ratio_factor _ _ _ _ q0,original_raw_eight_paid_ratio_factor _ _ _ _ p0]
  simp only [add_div]

private theorem earlier_block_mass_smul
    (x c : K) (u : Fin 18→K) :
    originalAllowedBlockMass A b x (c • u)=c*originalAllowedBlockMass A b x u := by
  simp only [originalAllowedBlockMass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem original_raw_eight_earlier_normalized_seed_mass
    (x : K) (B0 : originalAllowedBlockMass A b x b≠0)
    (terminal : reflectedClock A (Fin.last 17)=0) (k : ℕ) :
    originalAllowedBlockMass A b x (reflectedStageRow A b (k+1))/originalAllowedBlockMass A b x b=
      ((k+2:ℕ):K)*
        (rawEightEarlierCompensator A b x (fun i=>b i*(reflectedClock A i)^(k+1))+
          rawEightNormalizedBlockTap A b x literalRawEightFifthLast18*
            (reflectedClock A literalRawEightFifthLast18)^k+
          rawEightNormalizedBlockTap A b x literalRawEightFourthLast18*
            (reflectedClock A literalRawEightFourthLast18)^k+
          rawEightNormalizedBlockTap A b x literalRawEightThirdLast18*
            (reflectedClock A literalRawEightThirdLast18)^k+
          rawEightNormalizedBlockTap A b x penultimate18*(reflectedClock A penultimate18)^k)-
        (1-x)^(k+2) := by
  let w : Fin 18→K := fun i=>b i*(reflectedClock A i)^(k+1)
  have endW : w (Fin.last 17)=0 := by
    change b (Fin.last 17)*(reflectedClock A (Fin.last 17))^(k+1)=0
    rw [terminal,zero_pow (Nat.succ_ne_zero k),mul_zero]
  have form : reflectedStageRow A b (k+1)=
      ((k+2:ℕ):K) • mat A.transpose w - (fun i=>b i*(reflectedClock A i)^(k+2)) := rfl
  rw [form,original_allowed_block_mass_sub,earlier_block_mass_smul,
    original_allowed_block_weighted_power_exact,
    original_raw_eight_earlier_transpose_mass x w endW]
  unfold rawEightNormalizedBlockTap
  simp only [w,pow_succ]
  field_simp [B0]

#print axioms original_allowed_block_tap_at_origin_zero
#print axioms original_allowed_block_tap_before_actual_min_zero
#print axioms original_raw_eight_earlier_transpose_mass
#print axioms original_raw_eight_earlier_normalized_transpose_mass
#print axioms original_raw_eight_earlier_normalized_seed_mass

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
