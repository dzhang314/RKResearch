module
public import ERK12WidthEighteenMinimumLiteralRawEightEarlierTransport
public import ERK12WidthEighteenMinimumLiteralRawEightNormalizedTailRows
public import ERK12RawEightEarlierCompensatorScalar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The exact original earlier-compensation identity. All taps
come from the whole old allowed block, including possible
physical origin, and every actual early donor is accounted for.
No old-block support cutoff or individual early b is assumed. -/
theorem original_raw_eight_earlier_compensation_identity
    (strict : ∀ i j,i≤j → A i j=0)
    (yt : reflectedClock A (Fin.last 17)=0) (ht : quadraticSeed A b (Fin.last 17)=0)
    (s0 : b literalRawEightFifthLast18*reflectedClock A literalRawEightFifthLast18≠0)
    (r0 : b rawEightReadR*reflectedClock A rawEightReadR≠0)
    (q0 : b rawEightReadQ*reflectedClock A rawEightReadQ≠0)
    (p0 : b rawEightReadP*reflectedClock A rawEightReadP≠0)
    {x old : K}
    (freshMass : originalAllowedBlockMass A b x b≠0)
    (oldMass : originalAllowedBlockMass A b old b≠0)
    (repeatPool : originalAllowedClockPool A b x={literalRawEightFifthLast18,rawEightReadR})
    (rTap : originalAllowedBlockTap A b x rawEightReadR≠0)
    (hR : quadraticSeed A b rawEightReadR≠0)
    (freshQuiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0)
    (oldQuiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b old w=0) :
    originalAllowedBlockMass A b old b*reflectedClock A rawEightReadP*
      (1-old)^2*((1-old)-(1-x))^2=
      2*∑ i∈originalRawEightEarlySlots,originalAllowedBlockTap A b old i*
        (reflectedClock A i-(1-x))*
          (reflectedClock A rawEightReadP*b i*reflectedClock A i*(2*reflectedClock A i-(1-x))+
            (2*reflectedClock A rawEightReadP-(1-x))*quadraticSeed A b i) := by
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
  let U := originalRawEightEarlySlots
  let η := originalAllowedBlockTap A b old
  let B := originalAllowedBlockMass A b old b
  let D (k : ℕ) := rawEightEarlierCompensator A b old (fun i=>b i*(y i)^(k+1))
  let E (w : Fin 18→K) := rawEightEarlierCompensator A b old w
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
      E w+γ s*N w s+γ r*N w r+γ q*N w q+γ p*N w p=0 := by
    have e : originalAllowedBlockMass A b old (mat A.transpose w)/B=
        E w+γ s*N w s+γ r*N w r+γ q*N w q+γ p*N w p :=
      original_raw_eight_earlier_normalized_transpose_mass old s0 r0 q0 p0 w term
    rw [oldQuiet _ paid,zero_div] at e
    exact e.symm
  have βH := freshT H ht gThree
  have βY : z*β r*N H r+u*β q*N H q+v*β p*N H p=0 := by
    have e := freshT (Y H) endYH yh3
    rw [normY r,normY q,normY p,ry] at e
    linear_combination e
  have γH : (γ r-κ*γ s)*N H r+γ q*N H q+γ p*N H p+E H=0 := by
    have e := oldT H ht gThree
    rw [normS] at e
    linear_combination e
  have γY : z*(γ r-κ*γ s)*N H r+u*γ q*N H q+v*γ p*N H p+E (Y H)=0 := by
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
      ((k+2:ℕ):K)*(D k+γ s*z^k+γ r*z^k+γ q*u^k+γ p*v^k)=a^(k+2) := by
    have e : originalAllowedBlockMass A b old (reflectedStageRow A b (k+1))/B=
        ((k+2:ℕ):K)*(D k+γ s*(y s)^k+γ r*(y r)^k+γ q*u^k+γ p*v^k)-a^(k+2) :=
      original_raw_eight_earlier_normalized_seed_mass old oldMass yt k
    rw [oldQuiet _ paid,zero_div,sy,ry] at e
    exact sub_eq_zero.mp e.symm
  have β2 : 2*(β r+β q+β p)=z^2 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_zero,mul_one] using freshM 0 hThree
  have β3 : 3*(β r*z+β q*u+β p*v)=z^3 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using freshM 1 jThree
  have β4 : 4*(β r*z^2+β q*u^2+β p*v^2)=z^4 := by
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using freshM 2 (original_raw_eight_quartic_step_three A b)
  have γ2 : 2*(γ s+γ r+γ q+γ p+D 0)=a^2 := by
    have e : 2*(D 0+γ s+γ r+γ q+γ p)=a^2 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_zero,mul_one] using oldM 0 hThree
    linear_combination e
  have γ3 : 3*(γ s*z+γ r*z+γ q*u+γ p*v+D 1)=a^3 := by
    have e : 3*(D 1+γ s*z+γ r*z+γ q*u+γ p*v)=a^3 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using oldM 1 jThree
    linear_combination e
  have γ4 : 4*(γ s*z^2+γ r*z^2+γ q*u^2+γ p*v^2+D 2)=a^4 := by
    have e : 4*(D 2+γ s*z^2+γ r*z^2+γ q*u^2+γ p*v^2)=a^4 := by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using oldM 2 (original_raw_eight_quartic_step_three A b)
    linear_combination e
  have βr : β r≠0 := div_ne_zero (mul_ne_zero rTap r0) freshMass
  have Hr : N H r≠0 := div_ne_zero hR r0
  have residual := raw_eight_earlier_compensator_residual a z u v κ
    (β r) (β q) (β p) (γ s) (γ r) (γ q) (γ p) (N H r) (N H q) (N H p)
    (D 0) (D 1) (D 2) (E H) (E (Y H)) βr Hr vNe βH βY γH γY β2 β3 β4 γ2 γ3 γ4
  have hNormP : N H p= -v := (original_raw_eight_normalized_last_three_reads strict yt ht r0 q0 p0).hP
  rw [hNormP] at residual
  let D0 := originalRawEightEarlyTapNumerator A b old (fun i=>b i*y i)
  let D1 := originalRawEightEarlyTapNumerator A b old (fun i=>b i*(y i)^2)
  let D2 := originalRawEightEarlyTapNumerator A b old (fun i=>b i*(y i)^3)
  let E0 := originalRawEightEarlyTapNumerator A b old H
  let E1 := originalRawEightEarlyTapNumerator A b old (Y H)
  have D0eq : D 0=D0/B := by simp [D,D0,B,pow_one]
  have D1eq : D 1=D1/B := rfl
  have D2eq : D 2=D2/B := rfl
  change -v*a^2*(a-z)^2= -v*(4*D 2-6*z*D 1+2*z^2*D 0)+
    2*(2*v-z)*(z*(E0/B)-E1/B) at residual
  rw [D0eq,D1eq,D2eq] at residual
  field_simp [show B≠0 from oldMass] at residual
  have scalar : B*v*a^2*(a-z)^2=v*(4*D2-6*z*D1+2*z^2*D0)+2*(2*v-z)*(E1-z*E0) := by
    linear_combination -residual
  change B*v*a^2*(a-z)^2=2*∑ i∈U,η i*(y i-z)*
    (v*b i*y i*(2*y i-z)+(2*v-z)*H i)
  calc
    _=v*(4*D2-6*z*D1+2*z^2*D0)+2*(2*v-z)*(E1-z*E0) := scalar
    _=(∑ i∈U,(v*(4*(η i*(b i*(y i)^3))-6*z*(η i*(b i*(y i)^2))+
        2*z^2*(η i*(b i*y i)))+2*(2*v-z)*(η i*(y i*H i)-z*(η i*H i)))) := by
      dsimp only [D0,D1,D2,E0,E1,originalRawEightEarlyTapNumerator,U,η]
      simp only [mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,diag_apply,Y]
    _=_ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

#print axioms original_raw_eight_earlier_compensation_identity

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
