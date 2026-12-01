module
public import ERK12WidthEighteenMinimumLiteralRawEightMaximalCut
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev literalRawEightFourthLast18 : Fin 18 := 14

abbrev rawEightG (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  mat A.transpose (quadraticSeed A b)

abbrev rawEightJ (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  reflectedStageRow A b 2

abbrev rawEightK (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  mat A.transpose (rawEightG A b)

/-- At the fourth-last original coordinate, only the three
strictly later original rows can feed a transpose read. -/
theorem mat_transpose_literal_raw_eight_fourthlast
    (strict : ∀ i j,i≤j → A i j=0) (v : Fin 18→K) :
    mat A.transpose v literalRawEightFourthLast18=
      A literalRawEightThirdLast18 literalRawEightFourthLast18*v literalRawEightThirdLast18+
      A penultimate18 literalRawEightFourthLast18*v penultimate18+
      A (Fin.last 17) literalRawEightFourthLast18*v (Fin.last 17) := by
  classical
  let S : Finset (Fin 18) := {literalRawEightThirdLast18,penultimate18,Fin.last 17}
  have hcut (i : Fin 18) (_ : i∈Finset.univ) (out : i∉S) :
      A i literalRawEightFourthLast18*v i=0 := by
    have neqQ : i.val≠15 := fun e=>out (by
      have eq : i=literalRawEightThirdLast18 := Fin.ext e
      simp [S,eq])
    have neqP : i.val≠16 := fun e=>out (by
      have eq : i=penultimate18 := Fin.ext e
      simp [S,eq])
    have neqT : i.val≠17 := fun e=>out (by
      have eq : i=Fin.last 17 := Fin.ext e
      simp [S,eq])
    have before : i≤literalRawEightFourthLast18 := by
      change i.val≤14
      have := i.isLt
      omega
    rw [strict _ _ before,zero_mul]
  change (∑ i : Fin 18,A i literalRawEightFourthLast18*v i)=_
  calc
    _=∑ i∈S,A i literalRawEightFourthLast18*v i :=
      (Finset.sum_subset (Finset.subset_univ S) hcut).symm
    _=_ := by
      change (∑ i∈({literalRawEightThirdLast18,penultimate18,Fin.last 17} :
        Finset (Fin 18)),A i literalRawEightFourthLast18*v i)=_
      rw [Finset.sum_insert (by decide : literalRawEightThirdLast18∉
        ({penultimate18,Fin.last 17} : Finset (Fin 18))),
        Finset.sum_pair (by decide : penultimate18≠Fin.last 17)]
      rw [add_assoc]

theorem original_raw_eight_four_tail_flag_payment :
    quadraticSeed A b∈primitiveBack A b 2 ∧
    rawEightG A b∈primitiveBack A b 2 ∧
    rawEightG A b∈primitiveBack A b 3 ∧
    rawEightJ A b∈primitiveBack A b 3 ∧
    rawEightK A b∈primitiveBack A b 3 := by
  let C := monomialCredit A b
  have hOne : quadraticSeed A b∈adjointFlag A b C 1 :=
    adjointFlag_credit C 0 (monomial_mem_credit (A:=A) (b:=b) 0 1 (by decide))
  have gTwo : rawEightG A b∈adjointFlag A b C 2 :=
    adjointFlag_transpose C 1 (Submodule.mem_map_of_mem hOne)
  have jTwo : rawEightJ A b∈adjointFlag A b C 2 :=
    adjointFlag_credit C 1 (monomial_mem_credit (A:=A) (b:=b) 1 2 (by decide))
  exact ⟨adjointFlag_le_succ C 1 hOne,gTwo,adjointFlag_le_succ C 2 gTwo,
    adjointFlag_le_succ C 2 jTwo,adjointFlag_transpose C 2 (Submodule.mem_map_of_mem gTwo)⟩

/-- Exact original four-last-row expressions. The terminal's
quadratic and clock zeros are distinct inputs. -/
structure OriginalRawEightFourTailReads (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) : Prop where
  penH : quadraticSeed A b penultimate18=-(b penultimate18*(reflectedClock A penultimate18)^2)
  thirdH : quadraticSeed A b literalRawEightThirdLast18=
    2*(A penultimate18 literalRawEightThirdLast18*
      (reflectedClock A penultimate18*b penultimate18))-
      b literalRawEightThirdLast18*(reflectedClock A literalRawEightThirdLast18)^2
  penG : rawEightG A b penultimate18=0
  thirdG : rawEightG A b literalRawEightThirdLast18=
    A penultimate18 literalRawEightThirdLast18*quadraticSeed A b penultimate18
  fourthG : rawEightG A b literalRawEightFourthLast18=
    A literalRawEightThirdLast18 literalRawEightFourthLast18*quadraticSeed A b literalRawEightThirdLast18+
    A penultimate18 literalRawEightFourthLast18*quadraticSeed A b penultimate18
  penJ : rawEightJ A b penultimate18=-(b penultimate18*(reflectedClock A penultimate18)^3)
  thirdJ : rawEightJ A b literalRawEightThirdLast18=
    3*(A penultimate18 literalRawEightThirdLast18*
      (b penultimate18*(reflectedClock A penultimate18)^2))-
      b literalRawEightThirdLast18*(reflectedClock A literalRawEightThirdLast18)^3
  fourthJ : rawEightJ A b literalRawEightFourthLast18=
    3*(A literalRawEightThirdLast18 literalRawEightFourthLast18*
        (b literalRawEightThirdLast18*(reflectedClock A literalRawEightThirdLast18)^2)+
      A penultimate18 literalRawEightFourthLast18*
        (b penultimate18*(reflectedClock A penultimate18)^2))-
      b literalRawEightFourthLast18*(reflectedClock A literalRawEightFourthLast18)^3
  penK : rawEightK A b penultimate18=0
  thirdK : rawEightK A b literalRawEightThirdLast18=0
  fourthK : rawEightK A b literalRawEightFourthLast18=
    A literalRawEightThirdLast18 literalRawEightFourthLast18*
      (A penultimate18 literalRawEightThirdLast18*quadraticSeed A b penultimate18)

/-- The compensation-sensitive tail read is paid by original
strictness, separate clock/seed terminal zeros, and the exact
reflected seed formulas. No earlier clock block enters these
row-by-row identities. -/
theorem original_raw_eight_four_tail_reads
    (strict : ∀ i j,i≤j → A i j=0)
    (yt : reflectedClock A (Fin.last 17)=0)
    (ht : quadraticSeed A b (Fin.last 17)=0) :
    OriginalRawEightFourTailReads A b := by
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let y := reflectedClock A
  let h := quadraticSeed A b
  let hG := rawEightG A b
  let hJ := rawEightJ A b
  let hK := rawEightK A b
  let b2 : Fin 18→K := fun i=>b i*(y i)^2
  have ybEnd : diag y b (Fin.last 17)=0 := by
    change y (Fin.last 17)*b (Fin.last 17)=0
    rw [show y (Fin.last 17)=0 from yt,zero_mul]
  have b2End : b2 (Fin.last 17)=0 := by
    change b (Fin.last 17)*(y (Fin.last 17))^2=0
    rw [show y (Fin.last 17)=0 from yt,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have pH : h p=-(b p*(y p)^2) := by
    change quadraticSeed A b p=_
    rw [quadratic_seed_literal]
    change (2:K)*mat A.transpose (diag y b) p-diag y (diag y b) p=_
    rw [mat_transpose_penultimate strict,ybEnd,mul_zero,mul_zero,zero_sub]
    change -(y p*(y p*b p))=_
    ring
  have qH : h q=2*(A p q*(y p*b p))-b q*(y q)^2 := by
    change quadraticSeed A b q=_
    rw [quadratic_seed_literal]
    change (2:K)*mat A.transpose (diag y b) q-diag y (diag y b) q=_
    rw [mat_transpose_literal_raw_eight_thirdlast strict,ybEnd,mul_zero,add_zero]
    change (2:K)*(A p q*(y p*b p))-y q*(y q*b q)=_
    ring
  have endG : hG (Fin.last 17)=0 := mat_transpose_last strict h
  have pG : hG p=0 := by
    change mat A.transpose h p=0
    rw [mat_transpose_penultimate strict,show h (Fin.last 17)=0 from ht,mul_zero]
  have qG : hG q=A p q*h p := by
    change mat A.transpose h q=_
    rw [mat_transpose_literal_raw_eight_thirdlast strict,show h (Fin.last 17)=0 from ht,mul_zero,add_zero]
  have rG : hG r=A q r*h q+A p r*h p := by
    change mat A.transpose h r=_
    rw [mat_transpose_literal_raw_eight_fourthlast strict,show h (Fin.last 17)=0 from ht,mul_zero,add_zero]
  have formJ : hJ=(3:K) • mat A.transpose b2-(fun i=>b i*(y i)^3) := by
    change reflectedStageRow A b 2=_
    simp only [reflectedStageRow,Nat.reduceAdd,Nat.cast_ofNat,mat_apply,b2,y]
  have pJ : hJ p=-(b p*(y p)^3) := by
    rw [formJ]
    change (3:K)*mat A.transpose b2 p-b p*(y p)^3=_
    rw [mat_transpose_penultimate strict,b2End,mul_zero,mul_zero,zero_sub]
  have qJ : hJ q=3*(A p q*(b p*(y p)^2))-b q*(y q)^3 := by
    rw [formJ]
    change (3:K)*mat A.transpose b2 q-b q*(y q)^3=_
    rw [mat_transpose_literal_raw_eight_thirdlast strict,b2End,mul_zero,add_zero] <;> rfl
  have rJ : hJ r=3*(A q r*(b q*(y q)^2)+A p r*(b p*(y p)^2))-b r*(y r)^3 := by
    rw [formJ]
    change (3:K)*mat A.transpose b2 r-b r*(y r)^3=_
    rw [mat_transpose_literal_raw_eight_fourthlast strict,b2End,mul_zero,add_zero] <;> rfl
  have pK : hK p=0 := by
    change mat A.transpose hG p=0
    rw [mat_transpose_penultimate strict,endG,mul_zero]
  have qK : hK q=0 := by
    change mat A.transpose hG q=0
    rw [mat_transpose_literal_raw_eight_thirdlast strict]
    change A p q*hG p+A (Fin.last 17) q*hG (Fin.last 17)=0
    rw [pG,endG]
    simp only [mul_zero,zero_add]
  have rK : hK r=A q r*(A p q*h p) := by
    change mat A.transpose hG r=_
    rw [mat_transpose_literal_raw_eight_fourthlast strict]
    change A q r*hG q+A p r*hG p+A (Fin.last 17) r*hG (Fin.last 17)=_
    rw [qG,pG,endG]
    simp only [mul_zero,add_zero]
  exact ⟨pH,qH,pG,qG,rG,pJ,qJ,rJ,pK,qK,rK⟩

#print axioms mat_transpose_literal_raw_eight_fourthlast
#print axioms original_raw_eight_four_tail_flag_payment
#print axioms original_raw_eight_four_tail_reads

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
