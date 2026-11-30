module
public import SDIRKSevenFourClockRearZ9Tower
public import SDIRKSevenFourClockFinalGContacts
public import SDIRKSevenFourClockRearA16Sound
public import SDIRKSevenFourClockRearZ9Data
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
variable {K : Type} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic RZZ := rearZ9Ops
local instance (A : Type) [Arithmetic A] : Arithmetic (List A) := listArith A

section Tape
variable {A : Type} [Arithmetic A] (f : ProgramMap A K)
theorem rearZ9_pair_read (y l u : A) {z : K} (hy : f.f y=f.f l*z) :
    let h : Fin 3→K := ghostBank false (f.f u)
    let b : Fin 3→K := simpleZBank
    f.f (rearZ9Pairs y l u).1=(f.f l)^6*ghostPairTapeQ z h b ∧
    f.f (rearZ9Pairs y l u).2=(f.f l)^14*ghostPairTapeP z h b := by
  intro h b
  have h₀ (i : Fin 3) : f.f (ghostBank false u i)=h i := ghostBank_map f false u i
  have k₀ (i : Fin 3) : f.f (simpleZBank i)=b i := ghostFront_map f false u i
  have h₁ (i : Fin 4) : f.f (ghostAdvance (ghostBank false u) i)=ghostAdvance h i := by
    rw [ghostAdvance_map,show (fun j=>f.f (ghostBank false u j))=h from funext h₀]
  have k₁ (i : Fin 4) : f.f (ghostAdvance simpleZBank i)=ghostAdvance b i := by
    rw [ghostAdvance_map,show (fun j=>f.f (simpleZBank j))=b from funext k₀]
  unfold rearZ9Pairs
  dsimp only
  simp only [ProgramMap.mul,ProgramMap.add,ProgramMap.power,ProgramMap.sub,
    fourGScaledBeta_read f _ _ _ _ _ hy,h₀,k₀,h₁,k₁]
  constructor
  · rfl
  · unfold ghostPairTapeP
    simp only [native_pow,subR,native_num,Nat.reduceAdd,Nat.reduceSub]
    ring
end Tape

structure RearZ9Replays : Prop where
  tails : rearZ9TailPassed=true
  norm : rearZ9Norm≠0
  inverse : rearZ9UnitPassed rearZ9Weight rearZ9Norm=true

theorem rearZ9_actual_front_A_reads {z u : K} (hz : fourRearZF9 z=0)
    (q : causalQ z (arithmeticCoeffs u) zeroCausalCoeffs=0)
    (p : causalP z (arithmeticCoeffs u) zeroCausalCoeffs=0) :
    let f := rearZ9Read z hz
    let g := coeffListMap f u
    g.f rearZ9FrontA.1=0 ∧ g.f rearZ9FrontA.2=0 := by
  intro f g
  let y : List RZZ := [rearZ9Root]
  let l : List RZZ := numR 83
  let U : List RZZ := [numR 0,numR 1]
  have ry : g.f y=83*z := (ghostListRead_const f u _).trans (rearZ9Read_root z hz)
  have rl : g.f l=83 := by
    change g.f (numR 83)=83
    rw [ProgramMap.num,native_num] <;> norm_num
  have ru : g.f U=u := ghostListRead_root f u
  have pair := rearZ9_pair_read g y l U (z:=z) (by rw [ry,rl])
  rw [ru] at pair
  let H : Fin 3→K := ghostBank false u
  let B : Fin 3→K := simpleZBank
  let f₀ := ringProgram (RingHom.id K)
  have hh (i : Fin 3) : f₀.f (H i)=2*arithmeticCoeffs u i := by
    have b := ghostBank_read f₀ false u i
    simpa only [show f₀.f u=u from rfl,ghostBankScale,ghostBankGap,Bool.false_eq_true,↓reduceIte] using b
  have bb (i : Fin 3) : f₀.f (B i)=2*zeroCausalCoeffs i := simpleZeroBank_read f₀ i
  have q0 := ghostPairTapeQ_read f₀ z H B 2 2 _ _ hh bb
  have p0 := ghostPairTapeP_read f₀ z H B 2 2 _ _ hh bb
  change ghostPairTapeQ z H B=5040*36*(2*2)*causalQ z (arithmeticCoeffs u) zeroCausalCoeffs at q0
  change ghostPairTapeP z H B=5040^3*36*(2*2)^3*causalP z (arithmeticCoeffs u) zeroCausalCoeffs at p0
  have qp : rearZ9FrontA=rearZ9Pairs y l U := rfl
  have qr : g.f (rearZ9Pairs y l U).1=0 := pair.1.trans (by rw [q0,q,mul_zero,mul_zero])
  have pr : g.f (rearZ9Pairs y l U).2=0 := pair.2.trans (by rw [p0,p,mul_zero,mul_zero])
  rw [qp]
  exact ⟨qr,pr⟩

theorem no_rearZ9_front_A (r : RearZ9Replays) {z u : K} (hz : fourRearZF9 z=0)
    (q : causalQ z (arithmeticCoeffs u) zeroCausalCoeffs=0)
    (p : causalP z (arithmeticCoeffs u) zeroCausalCoeffs=0) : False := by
  let f := rearZ9Read z hz
  obtain ⟨a,b⟩ := rearZ9_actual_front_A_reads hz q p
  have t := r.tails
  simp only [rearZ9TailPassed,Bool.and_eq_true] at t
  have atail := coeffEval_of_zero f.f u _ _ t.1 (rearZ9Read_zero z hz)
  have btail := coeffEval_of_zero f.f u _ _ t.2 (rearZ9Read_zero z hz)
  have c : f.f rearZ9Const=0 := rearA16PseudoConst_zero f u _ _ a b atail btail
  have d := rearZ9Read_zero z hz _ r.inverse
  change f.f (rearZ9Weight*rearZ9Const ⊖ (rearZ9Norm:RZZ))=0 at d
  simp only [subR,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,ProgramMap.int,c,mul_zero,zero_add,neg_eq_zero] at d
  exact (Int.cast_ne_zero.mpr r.norm) d

#print axioms no_rearZ9_front_A
end
end RKResearch.Certified.MixedResidue.AAFour
end
