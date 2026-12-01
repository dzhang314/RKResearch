module
public import ERK12WidthEighteenMinimumLiteralRawEightFourTail
public import ERK12WidthEighteenMinimumLiteralRawEightPaidClockBlock
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def originalRawEightLastPair : Finset (Fin 18) := {literalRawEightThirdLast18,penultimate18}

def originalRawEightOffTerminalTail : Finset (Fin 18) :=
  insert literalRawEightFourthLast18 originalRawEightLastPair

private def tailPick (P : Finset (Fin 18)) (i : Fin 18) : K := if i∈P then 1 else 0

private theorem tailPick_mul (P : Finset (Fin 18)) (i : Fin 18) (v : K) :
    tailPick P i*v=if i∈P then v else 0 := by
  by_cases e : i∈P <;> simp [tailPick,e]

private theorem exact_tail_block_sum (P : Finset (Fin 18))
    (sub : P⊆originalRawEightOffTerminalTail) (v : Fin 18→K) :
    (∑ i∈P,v i)=
      tailPick P literalRawEightFourthLast18*v literalRawEightFourthLast18+
      tailPick P literalRawEightThirdLast18*v literalRawEightThirdLast18+
      tailPick P penultimate18*v penultimate18 := by
  classical
  calc
    (∑ i∈P,v i)=∑ i∈P,(if i∈P then v i else 0) := by
      exact Finset.sum_congr rfl fun i hi=>(ite_eq_left hi).symm
    _=∑ i∈originalRawEightOffTerminalTail,(if i∈P then v i else 0) :=
      Finset.sum_subset sub (fun i _ hi=>ite_eq_right hi)
    _=_ := by
      rw [originalRawEightOffTerminalTail,Finset.sum_insert (by decide :
        literalRawEightFourthLast18∉originalRawEightLastPair),
        originalRawEightLastPair,Finset.sum_pair (by decide :
          literalRawEightThirdLast18≠penultimate18)]
      simp only [tailPick_mul,add_assoc]

private theorem last_pair_le_nonunit_tail : originalRawEightLastPair⊆originalRawEightOffTerminalTail :=
  Finset.subset_insert _ _

private theorem tailPick_reflected_power (x : K) (i : Fin 18) (d : ℕ) :
    tailPick (originalAllowedClockPool A b x) i*(b i*(reflectedClock A i)^d)=
      tailPick (originalAllowedClockPool A b x) i*b i*(1-x)^d := by
  classical
  by_cases e : i∈originalAllowedClockPool A b x
  · have yi : reflectedClock A i=1-x := by
      change (1:K)-nodes A i=1-x
      rw [(mem_originalAllowedClockPool.mp e).2]
    simp only [tailPick,ite_eq_left e,yi,one_mul]
  · simp only [tailPick,ite_eq_right e,zero_mul]

/-- A nonzero-effective new block wholly in the physical q,p pair
cannot have both original h and A-transpose h total mass zero.
No conclusion is drawn for a block with earlier allowed peers. -/
theorem original_raw_eight_last_pair_block_earns_mark
    (reads : OriginalRawEightFourTailReads A b) {x : K}
    (sub : originalAllowedClockPool A b x⊆originalRawEightLastPair)
    (offUnit : x≠1) (weight : originalAllowedBlockMass A b x b≠0)
    (hp : quadraticSeed A b penultimate18≠0) :
    originalAllowedBlockMass A b x (quadraticSeed A b)≠0 ∨
      originalAllowedBlockMass A b x (rawEightG A b)≠0 := by
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let y := reflectedClock A
  let h := quadraticSeed A b
  let F := originalAllowedClockPool A b x
  let d (i : Fin 18) : K := tailPick F i
  let e := A p q
  have off : (1:K)-x≠0 := sub_ne_zero.mpr offUnit.symm
  have d0 : d r=0 := by
    have no : r∉F := fun inF=>(by decide : r∉originalRawEightLastPair) (sub inF)
    exact ite_eq_right no
  have sum (v : Fin 18→K) :
      originalAllowedBlockMass A b x v=d q*v q+d p*v p := by
    change (∑ i∈F,v i)=_
    rw [exact_tail_block_sum F (sub.trans last_pair_le_nonunit_tail)]
    change d r*v r+d q*v q+d p*v p=_
    rw [d0,zero_mul,zero_add]
  have sumG : originalAllowedBlockMass A b x (rawEightG A b)=d q*(e*h p) := by
    rw [sum,reads.thirdG,reads.penG,mul_zero,add_zero]
  have qRead : h q=2*(e*(y p*b p))-b q*(y q)^2 := reads.thirdH
  have pRead : h p=-(b p*(y p)^2) := reads.penH
  have sumH : originalAllowedBlockMass A b x h=
      2*(d q*e)*(y p*b p)-(1-x)^2*originalAllowedBlockMass A b x b := by
    calc
      _=d q*(2*(e*(y p*b p))-b q*(y q)^2)-d p*(b p*(y p)^2) := by
        rw [sum,qRead,pRead]
        change d q*(2*(e*(y p*b p))-b q*(y q)^2)+d p*(-(b p*(y p)^2))=_
        ring
      _=2*(d q*e)*(y p*b p)-(d q*(b q*(y q)^2)+d p*(b p*(y p)^2)) := by ring
      _=_ := by
        rw [show d q*(b q*(y q)^2)=d q*b q*(1-x)^2 from tailPick_reflected_power x q 2,
          show d p*(b p*(y p)^2)=d p*b p*(1-x)^2 from tailPick_reflected_power x p 2,
          sum b]
        ring
  by_cases gz : originalAllowedBlockMass A b x (rawEightG A b)=0
  · refine Or.inl ?_
    have e0 : d q*e=0 := (mul_eq_zero.mp (show (d q*e)*h p=0 by
      rw [mul_assoc,←sumG,gz])).resolve_right hp
    rw [sumH,e0,mul_zero,zero_mul,zero_sub,neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ off) weight
  · exact Or.inr gz

/-- At a second new block which contains r and only actual late
nonunit rows, zero total G,J,K masses are impossible. The K mass
receives no hidden earlier coordinate or terminal contribution.
The weighted compensation is kept explicit in scalar M. -/
theorem original_raw_eight_fourthlast_block_compensation_false
    (reads : OriginalRawEightFourTailReads A b) {x : K}
    (sub : originalAllowedClockPool A b x⊆originalRawEightOffTerminalTail)
    (contains : literalRawEightFourthLast18∈originalAllowedClockPool A b x)
    (offUnit : x≠1) (weight : originalAllowedBlockMass A b x b≠0)
    (hp : quadraticSeed A b penultimate18≠0)
    (gz : originalAllowedBlockMass A b x (rawEightG A b)=0)
    (jz : originalAllowedBlockMass A b x (rawEightJ A b)=0)
    (kz : originalAllowedBlockMass A b x (rawEightK A b)=0) :
    False := by
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let y := reflectedClock A
  let h := quadraticSeed A b
  let F := originalAllowedClockPool A b x
  let d (i : Fin 18) : K := tailPick F i
  let e := A p q
  let f := A q r
  let g := A p r
  let M := f*(b q*(y q)^2)+g*(b p*(y p)^2)+d q*e*(b p*(y p)^2)
  have off : (1:K)-x≠0 := sub_ne_zero.mpr offUnit.symm
  have d1 : d r=1 := ite_eq_left contains
  have rClock : y r=1-x := by
    change (1:K)-nodes A r=1-x
    rw [(mem_originalAllowedClockPool.mp contains).2]
  have sum (v : Fin 18→K) :
      originalAllowedBlockMass A b x v=v r+d q*v q+d p*v p := by
    change (∑ i∈F,v i)=_
    rw [exact_tail_block_sum F sub]
    change d r*v r+d q*v q+d p*v p=_
    rw [d1,one_mul]
  have sumG : originalAllowedBlockMass A b x (rawEightG A b)+M=2*(f*e)*(y p*b p) := by
    rw [sum,reads.fourthG,reads.thirdG,reads.penG,mul_zero,add_zero,reads.thirdH,reads.penH]
    change f*(2*(e*(y p*b p))-b q*(y q)^2)+g*(-(b p*(y p)^2))+
      d q*(e*(-(b p*(y p)^2)))+M=_
    dsimp only [M]
    ring
  have sumJ : originalAllowedBlockMass A b x (rawEightJ A b)-3*M=
      -((1-x)^3*originalAllowedBlockMass A b x b) := by
    calc
      _=-(b r*(y r)^3+d q*(b q*(y q)^3)+d p*(b p*(y p)^3)) := by
        rw [sum,reads.fourthJ,reads.thirdJ,reads.penJ]
        change 3*(f*(b q*(y q)^2)+g*(b p*(y p)^2))-b r*(y r)^3+
          d q*(3*(e*(b p*(y p)^2))-b q*(y q)^3)+d p*(-(b p*(y p)^3))-3*M=_
        dsimp only [M]
        ring
      _=_ := by
        rw [rClock,
          show d q*(b q*(y q)^3)=d q*b q*(1-x)^3 from tailPick_reflected_power x q 3,
          show d p*(b p*(y p)^3)=d p*b p*(1-x)^3 from tailPick_reflected_power x p 3,
          sum b]
        ring
  have sumK : originalAllowedBlockMass A b x (rawEightK A b)=f*(e*h p) := by
    rw [sum,reads.fourthK,reads.thirdK,reads.penK]
    simp only [mul_zero,add_zero]
    rfl
  have fe : f*e=0 := (mul_eq_zero.mp (show (f*e)*h p=0 by
    rw [mul_assoc,←sumK,kz])).resolve_right hp
  have m0 : M=0 := by simpa only [gz,zero_add,fe,mul_zero,zero_mul] using sumG
  rw [jz,m0,mul_zero,sub_zero] at sumJ
  exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ off) weight)) sumJ.symm

#print axioms original_raw_eight_last_pair_block_earns_mark
#print axioms original_raw_eight_fourthlast_block_compensation_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
