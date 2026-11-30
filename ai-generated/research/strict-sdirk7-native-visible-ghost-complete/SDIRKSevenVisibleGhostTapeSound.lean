module
public import SDIRKSevenVisibleGhostExactProgram
public import SDIRKSevenVisibleGhostSplit
public import SDIRKSevenAALeaderTower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped BigOperators Matrix

noncomputable section
variable {A K : Type*} [Arithmetic A] [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
variable (g : ProgramMap A K)

omit [CharZero K] in
theorem ghostSum_read (a : List A) : g.f (ghostSum a)=(a.map g.f).sum := by
  induction a with
  | nil => simp [ghostSum,ProgramMap.num,native_num]
  | cons c a ih =>
    change g.f (c+ghostSum a)=g.f c+(a.map g.f).sum
    rw [g.add,ih]

/-- This finite integer scalar multiplication covers every term of
all six beta contractions. No variable denominator is introduced. -/
theorem ghostBetaWeight_cast (i j k : Nat) (hi : i<4) (hj : j<4) (hk : k<3) :
    (ghostBetaWeight i j k:K)=5040*(Nat.factorial (i+k):K)*
      (Nat.factorial j:K)/(Nat.factorial (i+j+k+1):K) := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    norm_num [ghostBetaWeight,ghostFact,Nat.factorial]

theorem ghostBeta_read {m n : Nat} (hm : m≤4) (hn : n≤4) (z : A)
    (a : Fin m→A) (b : Fin n→A) (k : Nat) (hk : k<3) :
    g.f (ghostBeta z a b k)=5040*betaCross (g.f z) (fun i=>g.f (a i)) (fun j=>g.f (b j)) k := by
  unfold ghostBeta betaCross
  simp only [ghostSum_read g,List.map_ofFn,List.sum_ofFn,Function.comp_apply,ProgramMap.mul,ProgramMap.power,
    ProgramMap.num,native_num,native_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ghostBetaWeight_cast i.val j.val k (lt_of_lt_of_le i.isLt hm) (lt_of_lt_of_le j.isLt hn) hk]
  ring

theorem ghostAdvance_read (a : Fin 3→A) (i : Fin 4) :
    g.f (ghostAdvance a i)=6*causalAdvance (fun j=>g.f (a j)) i := by
  fin_cases i <;> norm_num [ghostAdvance,causalAdvance,ProgramMap.add,ProgramMap.mul,
    ProgramMap.neg,ProgramMap.num,ProgramMap.sub,native_num,subR] <;> ring

def ghostBankScale (scaled : Bool) : K := if scaled then 128 else 2
def ghostBankGap (scaled : Bool) (u : K) : K := if scaled then u/4 else u

theorem ghostBank_read (scaled : Bool) (u : A) (i : Fin 3) :
    g.f (ghostBank scaled u i)=(ghostBankScale scaled:K)*
      arithmeticCoeffs (ghostBankGap scaled (g.f u)) i := by
  cases scaled <;> fin_cases i <;>
    norm_num [ghostBank,ghostBankScale,ghostBankGap,arithmeticCoeffs,ProgramMap.add,
      ProgramMap.mul,ProgramMap.neg,ProgramMap.num,ProgramMap.sub,ProgramMap.power,
      native_num,native_pow,subR] <;> ring

omit [CharZero K] in
theorem causalAdvance_scale (d : K) (h : Fin 3→K) (i : Fin 4) :
    causalAdvance (fun j=>d*h j) i=d*causalAdvance h i := by
  fin_cases i <;> simp [causalAdvance] <;> ring

omit [CharZero K] in
theorem betaCross_scale {m n : Nat} (z d e : K) (h : Fin m→K) (r : Fin n→K) (k : Nat) :
    betaCross z (fun i=>d*h i) (fun j=>e*r j) k=d*e*betaCross z h r k := by
  unfold betaCross
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

section ArbitraryBanks
variable (z : A) (h b : Fin 3→A) (L E : K) (H B : Fin 3→K)
variable (F : ∀ i,g.f (h i)=L*H i) (R : ∀ i,g.f (b i)=E*B i)

include F in
private theorem ghost_advance_front (i : Fin 4) :
    g.f (ghostAdvance h i)=(6*L)*causalAdvance H i := by
  rw [ghostAdvance_read g]
  simp_rw [F,causalAdvance_scale]
  ring

include F R in
/-- Raw tape soundness with arbitrary scaled quadratic banks. This
form also applies to a zero phase or the later terminal-ghost bank. -/
theorem ghostPairTapeQ_read :
    g.f (ghostPairTapeQ z h b)=5040*36*(L*E)*causalQ (g.f z) H B := by
  unfold ghostPairTapeQ causalQ
  rw [ghostBeta_read g (by decide) (by decide) _ _ _ _ (by decide)]
  simp_rw [ghost_advance_front g h L H F,ghost_advance_front g b E B R,betaCross_scale]
  ring

include F R in
set_option maxHeartbeats 1500000 in
theorem ghostPairTapeP_read :
    g.f (ghostPairTapeP z h b)=5040^3*36*(L*E)^3*causalP (g.f z) H B := by
  have S (k : Nat) (hk : k<3) : g.f (ghostBeta z h b k)=
      5040*(L*E)*betaCross (g.f z) H B k := by
    rw [ghostBeta_read g (by decide) (by decide) _ _ _ _ hk]
    simp_rw [F,R,betaCross_scale]
    ring
  have T (k : Nat) (hk : k<3) : g.f (ghostBeta z h (ghostAdvance b) k)=
      5040*(L*(6*E))*betaCross (g.f z) H (causalAdvance B) k := by
    rw [ghostBeta_read g (by decide) (by decide) _ _ _ _ hk]
    simp_rw [F,ghost_advance_front g b E B R,betaCross_scale]
    ring
  have M : g.f (ghostBeta z (ghostAdvance h) b 1)=
      5040*((6*L)*E)*betaCross (g.f z) (causalAdvance H) B 1 := by
    rw [ghostBeta_read g (by decide) (by decide) _ _ _ _ (by decide)]
    simp_rw [ghost_advance_front g h L H F,R,betaCross_scale]
    ring
  change g.f (ghostBeta z h b 2*(ghostBeta z h (ghostAdvance b) 0)⇈2 ⊖
    (ghostBeta z h (ghostAdvance b) 1+ghostBeta z (ghostAdvance h) b 1)*
      ghostBeta z h b 1*ghostBeta z h (ghostAdvance b) 0+
    ghostBeta z h (ghostAdvance b) 1*ghostBeta z (ghostAdvance h) b 1*ghostBeta z h b 0)=
      5040^3*36*(L*E)^3*causalP (g.f z) H B
  simp only [ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.power,native_pow,
    S 0 (by decide),S 1 (by decide),S 2 (by decide),T 0 (by decide),T 1 (by decide),M,
    subR,causalP,causalT,causalL,causalM]
  ring

end ArbitraryBanks

theorem ghostTapeQ_read (scaled : Bool) (z u v : A) :
    g.f (ghostTapeQ scaled z u v)=5040*36*((ghostBankScale scaled:K)*2)*
      causalQ (g.f z) (arithmeticCoeffs (ghostBankGap scaled (g.f u))) (arithmeticCoeffs (g.f v)) :=
  ghostPairTapeQ_read g _ _ _ _ _ _ _ (ghostBank_read g scaled u) (ghostBank_read g false v)

theorem ghostTapeP_read (scaled : Bool) (z u v : A) :
    g.f (ghostTapeP scaled z u v)=5040^3*36*((ghostBankScale scaled:K)*2)^3*
      causalP (g.f z) (arithmeticCoeffs (ghostBankGap scaled (g.f u))) (arithmeticCoeffs (g.f v)) :=
  ghostPairTapeP_read g _ _ _ _ _ _ _ (ghostBank_read g scaled u) (ghostBank_read g false v)

#print axioms ghostTapeQ_read
#print axioms ghostTapeP_read
end
end RKResearch.Certified.MixedResidue.AAFour
end
