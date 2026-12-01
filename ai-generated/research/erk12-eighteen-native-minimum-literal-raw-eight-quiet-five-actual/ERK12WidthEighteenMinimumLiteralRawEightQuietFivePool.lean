module
public import ERK12WidthEighteenMinimumLiteralRawEightNormalizedTailRows
public import ERK12RawEightQuietFiveTailScalar
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Literal five-tail quiet-block necessity. The entire block is
assumed to lie in original slots 13–16. Only the actual original
primitive step-three rows are used, never a step-four output.
The algebra identifies r's clock and a nonzero A-indicator
read, and provides the exact scale-two alternatives. -/
theorem original_raw_eight_quiet_five_pool_necessary
    (strict : ∀ i j,i≤j → A i j=0)
    (yt : reflectedClock A (Fin.last 17)=0) (ht : quadraticSeed A b (Fin.last 17)=0)
    (r0 : b rawEightReadR*reflectedClock A rawEightReadR≠0)
    (q0 : b rawEightReadQ*reflectedClock A rawEightReadQ≠0)
    (p0 : b rawEightReadP*reflectedClock A rawEightReadP≠0)
    {x : K} (off : x≠1)
    (B0 : originalAllowedBlockMass A b x b≠0)
    (late : originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail)
    (quiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0) :
    nodes A rawEightReadR=x ∧ originalAllowedBlockTap A b x rawEightReadR≠0 ∧
      reflectedClock A rawEightReadQ≠1-x ∧
      (reflectedClock A rawEightReadP=1-x → 1-x=2*reflectedClock A rawEightReadQ) ∧
      (reflectedClock A rawEightReadQ=reflectedClock A rawEightReadP →
        1-x=2*reflectedClock A rawEightReadP) ∧
      (quadraticSeed A b rawEightReadR=0 → 1-x=2*reflectedClock A rawEightReadQ) := by
  let r := rawEightReadR
  let q := rawEightReadQ
  let p := rawEightReadP
  let y := reflectedClock A
  let a : K := 1-x
  let c := y r
  let u := y q
  let v := y p
  let e := rawEightEdgeE A b
  let f := rawEightEdgeF A b
  let g := rawEightEdgeG A b
  let H := quadraticSeed A b
  let G := rawEightG A b
  let J := rawEightJ A b
  let Y := diag y
  let β (i : Fin 18) := rawEightNormalizedBlockTap A b x i
  let N (w : Fin 18→K) (i : Fin 18) := rawEightNormalizedTailRow A b w i
  let C := monomialCredit A b
  have rows := original_raw_eight_normalized_last_three_reads strict yt ht r0 q0 p0
  have mPay (k : ℕ) (paid : reflectedStageRow A b (k+1)∈primitiveBack A b 3) :
      ((k+2:ℕ):K)*(β r*c^k+β q*u^k+β p*v^k)=a^(k+2) := by
    have raw : originalAllowedBlockMass A b x (reflectedStageRow A b (k+1))/
        originalAllowedBlockMass A b x b=
        ((k+2:ℕ):K)*(β r*c^k+β q*u^k+β p*v^k)-a^(k+2) :=
      original_raw_eight_normalized_reflected_seed_mass strict late B0 yt k
    rw [quiet _ paid,zero_div] at raw
    exact sub_eq_zero.mp raw.symm
  have tPay (w : Fin 18→K) (term : w (Fin.last 17)=0)
      (paid : mat A.transpose w∈primitiveBack A b 3) :
      β r*N w r+β q*N w q+β p*N w p=0 := by
    have raw : originalAllowedBlockMass A b x (mat A.transpose w)/originalAllowedBlockMass A b x b=
        β r*N w r+β q*N w q+β p*N w p :=
      original_raw_eight_normalized_transpose_mass strict late B0 r0 q0 p0 w term
    rw [quiet _ paid,zero_div] at raw
    exact raw.symm
  have hOne : H∈primitiveBack A b 1 :=
    adjointFlag_credit C 0 (monomial_mem_credit (A:=A) (b:=b) 0 1 (by decide))
  have yHTwo : Y H∈primitiveBack A b 2 := adjointFlag_clock C 1 (Submodule.mem_map_of_mem hOne)
  obtain ⟨hTwo,_,gThree,jThree,kThree⟩ := original_raw_eight_four_tail_flag_payment (A:=A) (b:=b)
  have hThree : H∈primitiveBack A b 3 := adjointFlag_le_succ C 2 hTwo
  have jTwo : J∈primitiveBack A b 2 := original_raw_eight_cubic_step_two A b
  have jy : mat A.transpose J∈primitiveBack A b 3 := adjointFlag_transpose C 2 (Submodule.mem_map_of_mem jTwo)
  have hy : mat A.transpose (Y H)∈primitiveBack A b 3 :=
    adjointFlag_transpose C 2 (Submodule.mem_map_of_mem yHTwo)
  have gEnd : G (Fin.last 17)=0 := mat_transpose_last strict H
  have jEnd : J (Fin.last 17)=0 := raw_eight_quartic_compensation_cubic_end strict yt
  have yhEnd : (Y H) (Fin.last 17)=0 := by
    change y (Fin.last 17)*H (Fin.last 17)=0
    rw [show y (Fin.last 17)=0 from yt,zero_mul]
  have m2 : 2*(β r+β q+β p)=a^2 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_zero,mul_one] using mPay 0 hThree
  have m3 : 3*(β r*c+β q*u+β p*v)=a^3 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using mPay 1 jThree
  have m4 : 4*(β r*c^2+β q*u^2+β p*v^2)=a^4 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using mPay 2 (original_raw_eight_quartic_step_three A b)
  have hR : N H r=2*(f+g)-c := rows.hR
  have hQ : N H q=2*e-u := rows.hQ
  have hP : N H p= -v := rows.hP
  have gR : N G r=f*N H q+g*N H p := rows.gR
  have gQ : N G q=e*N H p := rows.gQ
  have gP : N G p=0 := rows.gP
  have jR : N J r=3*(u*f+v*g)-c^2 := rows.jR
  have jQ : N J q=3*v*e-u^2 := rows.jQ
  have jP : N J p= -v^2 := rows.jP
  have first : 6*(β r*(f+g)+β q*e)=a^3 := by
    have e0 := tPay H ht gThree
    rw [hR,hQ,hP] at e0
    linear_combination 3*e0+m3
  have shift : 8*(β r*c*(f+g)+β q*u*e)=a^4 := by
    have e0 := tPay (Y H) yhEnd hy
    have yR : N (Y H) r=c*N H r := raw_eight_normalized_diag_row H r
    have yQ : N (Y H) q=u*N H q := raw_eight_normalized_diag_row H q
    have yP : N (Y H) p=v*N H p := raw_eight_normalized_diag_row H p
    rw [yR,yQ,yP,hR,hQ,hP] at e0
    linear_combination 4*e0+m4
  have second : 12*(β r*(u*f+v*g)+β q*v*e)=a^4 := by
    have e0 := tPay J jEnd jy
    rw [jR,jQ,jP] at e0
    linear_combination 4*e0+m4
  have chain : 24*(β r*f*e)=a^4 := by
    have e0 := tPay G gEnd kThree
    rw [gR,gQ,gP,hQ,hP] at e0
    linear_combination 12*e0+second
  have a0 : a≠0 := sub_ne_zero.mpr off.symm
  have v0 : v≠0 := (mul_ne_zero_iff.mp p0).2
  obtain ⟨cr,br,uNe,compP,compPair,compH⟩ :=
    raw_eight_quiet_five_tail_scalar_necessity a c u v (β r) (β q) (β p) e f g a0 v0
      m2 m3 m4 first shift second chain
  have node : nodes A r=x := by
    change (1:K)-nodes A r=1-x at cr
    simpa only [sub_sub_cancel] using congrArg (fun t : K=>1-t) cr
  refine ⟨node,fun z=>br (raw_eight_normalized_tap_zero_of_actual_zero z),uNe,compP,compPair,?_⟩
  intro zeroH
  apply compH
  have e0 := hR
  have numerator : N H r=0 := by
    change H r/(b r*y r)=0
    rw [show H r=0 from zeroH,zero_div]
  rw [numerator] at e0
  exact sub_eq_zero.mp e0.symm

#print axioms original_raw_eight_quiet_five_pool_necessary

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
