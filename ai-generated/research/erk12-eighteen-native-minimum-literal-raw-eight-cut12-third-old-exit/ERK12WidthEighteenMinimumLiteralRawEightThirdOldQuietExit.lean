module
public import ERK12WidthEighteenMinimumLiteralRawEightThirdOldTransport
public import ERK12WidthEighteenMinimumLiteralRawEightNormalizedTailRows
public import ERK12RawEightThirdOldMomentScalar
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Two completely quiet whole original pools cannot have these
different clocks: the first is the genuine repeat {s,r}, and the
second has no allowed representative before physical row 12.
The second's extra s donor is explicitly collapsed through the
opposite h reads, never deleted. No assertion is made about an
old pool with any earlier allowed representative. -/
theorem original_raw_eight_third_old_quiet_exit
    (strict : ∀ i j,i≤j → A i j=0)
    (yt : reflectedClock A (Fin.last 17)=0) (ht : quadraticSeed A b (Fin.last 17)=0)
    (s0 : b literalRawEightFifthLast18*reflectedClock A literalRawEightFifthLast18≠0)
    (r0 : b rawEightReadR*reflectedClock A rawEightReadR≠0)
    (q0 : b rawEightReadQ*reflectedClock A rawEightReadQ≠0)
    (p0 : b rawEightReadP*reflectedClock A rawEightReadP≠0)
    {x old : K} (different : x≠old) (oldOff : old≠1)
    (freshMass : originalAllowedBlockMass A b x b≠0)
    (oldMass : originalAllowedBlockMass A b old b≠0)
    (repeatPool : originalAllowedClockPool A b x={literalRawEightFifthLast18,rawEightReadR})
    (oldEarly : ∀ i∈originalAllowedClockPool A b old,(12:ℕ) ≤ i.val)
    (rTap : originalAllowedBlockTap A b x rawEightReadR≠0)
    (hR : quadraticSeed A b rawEightReadR≠0)
    (hP : quadraticSeed A b rawEightReadP≠0)
    (freshQuiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0)
    (oldQuiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b old w=0) :
    False := by
  classical
  let s := literalRawEightFifthLast18
  let r := rawEightReadR
  let q := rawEightReadQ
  let p := rawEightReadP
  let y := reflectedClock A
  let z : K := 1-x
  let a : K := 1-old
  let u := y q
  let v := y p
  let β (i : Fin 18) := rawEightNormalizedBlockTap A b x i
  let γ (i : Fin 18) := rawEightNormalizedBlockTap A b old i
  let H := quadraticSeed A b
  let Y := diag y
  let N (w : Fin 18→K) (i : Fin 18) := rawEightNormalizedTailRow A b w i
  let κ := (b r*y r)/(b s*y s)
  let C := monomialCredit A b
  have inS : s∈originalAllowedClockPool A b x := by rw [repeatPool] <;> decide
  have inR : r∈originalAllowedClockPool A b x := by rw [repeatPool] <;> decide
  have readClock (i : Fin 18) (hi : i∈originalAllowedClockPool A b x) : y i=z := by
    change (1:K)-nodes A i=1-x
    rw [(mem_originalAllowedClockPool.mp hi).2]
  have sy : y s=z := readClock s inS
  have ry : y r=z := readClock r inR
  have vNe : z≠v := by
    intro same
    have node : nodes A p=x := by
      change (1:K)-x=1-nodes A p at same
      have eq : x=nodes A p := by
        simpa only [sub_sub_cancel] using congrArg (fun t : K=>1-t) same
      exact eq.symm
    have pin : p∈originalAllowedClockPool A b x :=
      mem_originalAllowedClockPool.mpr ⟨Or.inr (mul_ne_zero_iff.mp p0).1,node⟩
    rw [repeatPool] at pin
    exact (by decide : p∉({s,r}:Finset (Fin 18))) pin
  have late : originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail := by
    rw [repeatPool]
    decide
  have hOne : H∈primitiveBack A b 1 :=
    adjointFlag_credit C 0 (monomial_mem_credit (A:=A) (b:=b) 0 1 (by decide))
  have yh2 : Y H∈primitiveBack A b 2 := adjointFlag_clock C 1 (Submodule.mem_map_of_mem hOne)
  have yh3 : mat A.transpose (Y H)∈primitiveBack A b 3 :=
    adjointFlag_transpose C 2 (Submodule.mem_map_of_mem yh2)
  obtain ⟨hTwo,_,gThree,jThree,_⟩ := original_raw_eight_four_tail_flag_payment (A:=A) (b:=b)
  have hThree : H∈primitiveBack A b 3 := adjointFlag_le_succ C 2 hTwo
  have endYH : (Y H) (Fin.last 17)=0 := by
    change y (Fin.last 17)*H (Fin.last 17)=0
    rw [show y (Fin.last 17)=0 from yt,zero_mul]
  have opposite : H s= -H r := by
    have paid := freshQuiet H hThree
    change (∑ i∈originalAllowedClockPool A b x,H i)=0 at paid
    rw [repeatPool,Finset.sum_pair (by decide : s≠r)] at paid
    exact eq_neg_of_add_eq_zero_left paid
  have normS : N H s= -κ*N H r := by
    change H s/(b s*y s)=-((b r*y r)/(b s*y s))*(H r/(b r*y r))
    rw [opposite,neg_div]
    have f := original_raw_eight_paid_ratio_factor (1:K) (H r) (b r*y r) (b s*y s) r0
    simp only [one_mul] at f
    rw [neg_mul,f]
  have normY (i : Fin 18) : N (Y H) i=y i*N H i := raw_eight_normalized_diag_row H i
  have freshT (w : Fin 18→K) (term : w (Fin.last 17)=0)
      (paid : mat A.transpose w∈primitiveBack A b 3) :
      β r*N w r+β q*N w q+β p*N w p=0 := by
    have e : originalAllowedBlockMass A b x (mat A.transpose w)/originalAllowedBlockMass A b x b=
        β r*N w r+β q*N w q+β p*N w p :=
      original_raw_eight_normalized_transpose_mass strict late freshMass r0 q0 p0 w term
    rw [freshQuiet _ paid,zero_div] at e
    exact e.symm
  have oldT (w : Fin 18→K) (term : w (Fin.last 17)=0)
      (paid : mat A.transpose w∈primitiveBack A b 3) :
      γ s*N w s+γ r*N w r+γ q*N w q+γ p*N w p=0 := by
    have e : originalAllowedBlockMass A b old (mat A.transpose w)/originalAllowedBlockMass A b old b=
        γ s*N w s+γ r*N w r+γ q*N w q+γ p*N w p :=
      original_raw_eight_third_old_normalized_transpose_mass strict oldEarly s0 r0 q0 p0 w term
    rw [oldQuiet _ paid,zero_div] at e
    exact e.symm
  have βH := freshT H ht gThree
  have βY : z*β r*N H r+u*β q*N H q+v*β p*N H p=0 := by
    have e := freshT (Y H) endYH yh3
    rw [normY r,normY q,normY p,ry] at e
    linear_combination e
  have γH : (γ r-κ*γ s)*N H r+γ q*N H q+γ p*N H p=0 := by
    have e := oldT H ht gThree
    rw [normS] at e
    linear_combination e
  have γY : z*(γ r-κ*γ s)*N H r+u*γ q*N H q+v*γ p*N H p=0 := by
    have e := oldT (Y H) endYH yh3
    rw [normY s,normY r,normY q,normY p,sy,ry,normS] at e
    linear_combination e
  have freshM (k : ℕ) (paid : reflectedStageRow A b (k+1)∈primitiveBack A b 3) :
      ((k+2:ℕ):K)*(β r*z^k+β q*u^k+β p*v^k)=z^(k+2) := by
    have e : originalAllowedBlockMass A b x (reflectedStageRow A b (k+1))/
        originalAllowedBlockMass A b x b=
        ((k+2:ℕ):K)*(β r*(y r)^k+β q*u^k+β p*v^k)-z^(k+2) :=
      original_raw_eight_normalized_reflected_seed_mass strict late freshMass yt k
    rw [freshQuiet _ paid,zero_div,ry] at e
    exact sub_eq_zero.mp e.symm
  have oldM (k : ℕ) (paid : reflectedStageRow A b (k+1)∈primitiveBack A b 3) :
      ((k+2:ℕ):K)*(γ s*z^k+γ r*z^k+γ q*u^k+γ p*v^k)=a^(k+2) := by
    have e : originalAllowedBlockMass A b old (reflectedStageRow A b (k+1))/
        originalAllowedBlockMass A b old b=
        ((k+2:ℕ):K)*(γ s*(y s)^k+γ r*(y r)^k+γ q*u^k+γ p*v^k)-a^(k+2) :=
      original_raw_eight_third_old_normalized_seed_mass strict oldEarly oldMass yt k
    rw [oldQuiet _ paid,zero_div,sy,ry] at e
    exact sub_eq_zero.mp e.symm
  have β2 : 2*(β r+β q+β p)=z^2 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_zero,mul_one] using freshM 0 hThree
  have β3 : 3*(β r*z+β q*u+β p*v)=z^3 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using freshM 1 jThree
  have β4 : 4*(β r*z^2+β q*u^2+β p*v^2)=z^4 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using freshM 2 (original_raw_eight_quartic_step_three A b)
  have γ2 : 2*(γ s+γ r+γ q+γ p)=a^2 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_zero,mul_one] using oldM 0 hThree
  have γ3 : 3*(γ s*z+γ r*z+γ q*u+γ p*v)=a^3 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using oldM 1 jThree
  have γ4 : 4*(γ s*z^2+γ r*z^2+γ q*u^2+γ p*v^2)=a^4 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using oldM 2 (original_raw_eight_quartic_step_three A b)
  have a0 : a≠0 := sub_ne_zero.mpr oldOff.symm
  have βr : β r≠0 := div_ne_zero (mul_ne_zero rTap r0) freshMass
  have Hr : N H r≠0 := div_ne_zero hR r0
  have Hp : N H p≠0 := div_ne_zero hP p0
  have same := raw_eight_third_old_moments_force_repeat_clock a z u v κ
    (β r) (β q) (β p) (γ s) (γ r) (γ q) (γ p) (N H r) (N H q) (N H p)
    a0 βr Hr Hp vNe βH βY γH γY β2 β3 β4 γ2 γ3 γ4
  change (1:K)-old=1-x at same
  exact different (by simpa only [sub_sub_cancel] using congrArg (fun w : K=>1-w) same.symm)

#print axioms original_raw_eight_third_old_quiet_exit

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
