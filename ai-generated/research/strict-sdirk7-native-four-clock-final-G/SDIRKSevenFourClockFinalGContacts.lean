module
public import SDIRKSevenFourClockFinalGTower
public import SDIRKSevenCausalPseudoSound
public import SDIRKSevenFourClockGZSound
public import SDIRKSevenSingularSquareMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector
open scoped BigOperators Matrix

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
variable {K : Type} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GVVec := fourGVOps
local instance : Arithmetic GZVec := fourGZOps
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

section Tapes
variable {A : Type*} [Arithmetic A] (f : ProgramMap A K)

theorem fourGScaledBeta_read {m n : Nat} (y l : A) (h : Fin m→A) (k : Fin n→A)
    (j : Nat) {z : K} (hy : f.f y=f.f l*z) :
    f.f (fourGScaledBeta y l h k j)=
      (f.f l)^(m-1+(n-1))*ghostBeta z (fun i=>f.f (h i)) (fun i=>f.f (k i)) j := by
  have tr (B : List K) : ghostSum B=B.sum := by
    simpa only [show (ringProgram (RingHom.id K)).f=id from rfl,List.map_id,id_eq] using
      ghostSum_read (ringProgram (RingHom.id K)) B
  unfold fourGScaledBeta ghostBeta
  simp only [ghostSum_read f,tr,List.map_ofFn,List.sum_ofFn,Function.comp_def,ProgramMap.mul,
    ProgramMap.power,native_pow,ProgramMap.num,native_num,hy]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have le : i.val+t.val≤m-1+(n-1) := by have := i.isLt; have := t.isLt; omega
  rw [mul_pow]
  calc
    _ = ((f.f l)^(i.val+t.val)*(f.f l)^(m-1+(n-1)-(i.val+t.val)))*
        (f.f (h i)*f.f (k t)*z^(i.val+t.val)*(ghostBetaWeight i.val t.val j:K)) := by ring
    _ = _ := by rw [←pow_add,show i.val+t.val+(m-1+(n-1)-(i.val+t.val))=m-1+(n-1) by omega]

theorem simpleGBank_map (v : A) (i : Fin 3) :
    f.f (simpleGBank v i)=simpleGBank (f.f v) i := by
  unfold simpleGBank
  split_ifs <;> simp only [ProgramMap.num,ProgramMap.mul,ProgramMap.add,ProgramMap.neg]

theorem fourGPairTape_read (y l u v : A) {z : K} (hy : f.f y=f.f l*z) :
    let h : Fin 3→K := ghostBank false (f.f u)
    let b : Fin 3→K := simpleGBank (f.f v)
    f.f (fourGPairTape y l u v).1=(f.f l)^6*ghostPairTapeQ z h b ∧
    f.f (fourGPairTape y l u v).2=(f.f l)^14*ghostPairTapeP z h b := by
  intro h b
  have h₀ (i : Fin 3) : f.f (ghostBank false u i)=h i := ghostBank_map f false u i
  have k₀ (i : Fin 3) : f.f (simpleGBank v i)=b i := simpleGBank_map f v i
  have h₁ (i : Fin 4) : f.f (ghostAdvance (ghostBank false u) i)=ghostAdvance h i := by
    rw [ghostAdvance_map,show (fun j=>f.f (ghostBank false u j))=h from funext h₀]
  have k₁ (i : Fin 4) : f.f (ghostAdvance (simpleGBank v) i)=ghostAdvance b i := by
    rw [ghostAdvance_map,show (fun j=>f.f (simpleGBank v j))=b from funext k₀]
  unfold fourGPairTape
  dsimp only
  simp only [ProgramMap.mul,ProgramMap.add,ProgramMap.power,ProgramMap.sub,
    fourGScaledBeta_read f _ _ _ _ _ hy,h₀,k₀,h₁,k₁]
  constructor
  · rfl
  · unfold ghostPairTapeP
    simp only [native_pow,subR,native_num,Nat.reduceAdd,Nat.reduceSub]
    ring
end Tapes


end
end RKResearch.Certified.MixedResidue.AAFour
end
