module

public import ERK12WidthEighteenEigenLiteralThirdRows

@[expose] public section

/-! # Actual minimum-sextic noninvariant eigenrow alignment -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The clock-eigenrow chart with noninvariant true ninth annihilator
and minimum pure sextic rank reduces to the aligned chart at the
same width and ordinary order. Only the ordinary width-sixteen
order-eleven exclusion is an external floor input. -/
theorem actual_minimum_noninvariant_eigen_width_eighteen_aligns
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    {eig : K} (eigen : diag (nodes A) (firstSeed A b)=eig • firstSeed A b) :
    AlignedOrdinaryTwelveWidthEighteen K := by
  classical
  by_contra no
  have nonalign : firstSeed A b≠0 := fun e=>no ⟨A,b,strict,ho,e⟩
  obtain ⟨x,frame⟩ := actual_width_eighteen_noninvariant_eigen_literal_frame strict ho f6 no escape eigen
  let B := prefixMatrix A (Nat.le_succ 17)
  let w := literalTerminalFold x b
  let d := firstSeed B w
  let η := literalTerminalDiscrepancy A x
  let Y := reflectedClock B
  let j := eigenRetainedLast
  let p := eigenRetainedSecond
  let i := eigenRetainedThird
  let y := Y j
  let z := Y p
  let c := Y i
  let l := eigenRetainedRatio B
  let ν := c/y
  let s : K := if w i=0 then 1 else w i
  let k := d i/(s*y)
  let α := B j i*w j/(s*y)
  let β := B p i*w p/(s*y)
  let m := w i/s
  have data : EigenLiteralTailData B w := actual_eigen_literal_tail_data floor strict ho f6 no frame escape
  have st := prefix_strict_lower strict (Nat.le_succ 17)
  have yn : y≠0 := data.lastClock
  have sn : s≠0 := by
    by_cases e : w i=0
    · simp [s,e]
    · simpa [s,e] using e
  have syn : s*y≠0 := mul_ne_zero sn yn
  have cy : c=ν*y := (div_mul_cancel₀ c yn).symm
  have zy : z=l*y := (div_mul_cancel₀ z yn).symm
  have zn : z≠0 := by rw [zy]; exact mul_ne_zero data.ratioZero yn
  have di : d i=k*(s*y) := (div_mul_cancel₀ (d i) syn).symm
  have aNorm : B j i*w j=α*(s*y) := (div_mul_cancel₀ (B j i*w j) syn).symm
  have bNorm : B p i*w p=β*(s*y) := (div_mul_cancel₀ (B p i*w p) syn).symm
  have rows : FoldedEigenThirdRows l ν m k α β := eigen_literal_third_scaled_rows st data s sn
  have dead (az : α=0) (bz : β=0) (q : Fin 17) : B q i=0 := by
    have zj : B j i*w j=0 := by rw [aNorm,az,zero_mul]
    have zp : B p i*w p=0 := by rw [bNorm,bz,zero_mul]
    by_cases jq : q=j
    · rw [jq]
      exact (mul_eq_zero.mp zj).resolve_right data.lastLive
    · by_cases pq : q=p
      · rw [pq]
        exact (mul_eq_zero.mp zp).resolve_right data.secondLive
      · have jv : q.val≠16 := fun e=>jq (Fin.ext e)
        have pv : q.val≠15 := fun e=>pq (Fin.ext e)
        apply st
        change q.val≤14
        have := q.isLt
        omega
  by_cases wi : w i=0
  · have mz : m=0 := by change w i/s=0; rw [wi,zero_div]
    rw [mz] at rows
    by_cases dz : d i=0
    · have kz : k=0 := by change d i/(s*y)=0; rw [dz,zero_div]
      have h0 : α+β=0 := by simpa only [kz,zero_mul,add_zero] using rows.r0
      have h1 : 2*(α+l*β)=0 := by simpa only [kz,zero_mul,add_zero] using rows.r1
      have e : 2*(l-1)*β=0 := by linear_combination h1-2*h0
      have bz : β=0 := (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr data.ratioOne))
      have az : α=0 := by simpa only [bz,add_zero] using h0
      obtain ⟨D,v,st',h⟩ := strict_crop_one_unused_zero_weight (n:=16) st frame.orderEleven i (dead az bz) wi
      exact floor D v st' h
    · have kn : k≠0 := div_ne_zero dz syn
      obtain ⟨l3,n3⟩ := folded_eigen_third_raw_forces_repeat data.ratioZero data.ratioTwo kn rows
      have same : c=z := by
        rw [cy,zy]
        exact congrArg (fun a : K=>a*y) (n3.trans l3.symm)
      have cn : c≠0 := fun e=>zn (same.symm.trans e)
      have e := actual_eigen_literal_equal_clock_tail_ratio strict ho f6 nonalign frame escape
        (i:=i) (j:=p) (by decide) (by decide) same cn
      change w i*d p=w p*d i at e
      rw [wi,zero_mul] at e
      exact (mul_ne_zero data.secondLive dz) e.symm
  · have m1 : m=1 := by change w i/s=1; simpa [s,wi] using div_self wi
    rw [m1] at rows
    have n1 : ν≠1 := by
      intro e
      have same : c=y := by rw [cy,e,one_mul]
      exact actual_eigen_literal_live_tail_clock_ne strict ho f6 nonalign frame escape
        (i:=i) (j:=j) (by decide) (by decide) (by decide) wi data.lastLive
        (fun h=>yn (same.symm.trans h)) same
    have nl : ν≠l := by
      intro e
      have same : c=z := by rw [cy,zy,e]
      exact actual_eigen_literal_live_tail_clock_ne strict ho f6 nonalign frame escape
        (i:=i) (j:=p) (by decide) (by decide) (by decide) wi data.secondLive
        (fun h=>zn (same.symm.trans h)) same
    obtain ⟨n0,k0,a0,b0⟩ := folded_eigen_third_live_forces_unused_unit data.ratioZero
      data.ratioOne data.ratioTwo n1 nl rows
    have cz : c=0 := by rw [cy,n0,zero_mul]
    have dz : d i=0 := by rw [di,k0,zero_mul]
    have orig := actual_eigen_literal_first_and_last strict ho frame
    have q := congrFun orig.1 i
    change d i= -b (Fin.last 17)*η i at q
    have ηz : η i=0 := (mul_eq_zero.mp (q.symm.trans dz)).resolve_left
      (neg_ne_zero.mpr (actual_width_eighteen_last_physical_weight_ne_zero strict ho))
    have oldOff := (actual_width_eighteen_nonalignable_terminal_contacts strict ho no).1
    exact no (literal_fold_unused_unit_aligns strict ho (by decide) frame.sameClock oldOff
      i wi cz (dead a0 b0) ηz)

#print axioms actual_minimum_noninvariant_eigen_width_eighteen_aligns

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
