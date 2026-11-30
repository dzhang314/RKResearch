module
public import SDIRKSevenFourClockRearA16Tower
public import SDIRKSevenFourClockFinalGContacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section
set_option linter.unusedSectionVars false
variable {A K : Type} [Arithmetic A] [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
variable (f : ProgramMap A K)

theorem rearA16Bank_scaled (n d : A) (v : K) (h : f.f n=f.f d*v) (i : Fin 3) :
    f.f (rearA16Bank n d i)= (2*(f.f d)^3)*arithmeticCoeffs v i := by
  fin_cases i <;>
    norm_num [rearA16Bank,arithmeticCoeffs,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,
      ProgramMap.num,ProgramMap.sub,ProgramMap.power,native_num,native_pow,subR,h] <;> ring

theorem rearA16_pairs_raw (front : Bool) (y l u n d : A) {z : K} (hy : f.f y=f.f l*z) :
    let h := fun i=>f.f ((if front then ghostBank false u else simpleZBank) i)
    let k := fun i=>f.f (rearA16Bank n d i)
    f.f (rearA16Pairs front y l u n d).1=(f.f l)^6*ghostPairTapeQ z h k ∧
    f.f (rearA16Pairs front y l u n d).2=(f.f l)^14*ghostPairTapeP z h k := by
  intro h k
  unfold rearA16Pairs
  dsimp only
  simp only [ProgramMap.mul,ProgramMap.add,ProgramMap.power,ProgramMap.sub,
    fourGScaledBeta_read f _ _ _ _ _ hy,ghostAdvance_map]
  constructor
  · rfl
  · unfold ghostPairTapeP
    simp only [native_pow,subR,Nat.reduceAdd,Nat.reduceSub]
    ring

theorem rearA16_pairs_zero (front : Bool) (y l u n d : A) {z v : K} (hy : f.f y=f.f l*z)
    (hv : f.f n=f.f d*v) :
    (causalQ z (causalPhaseCoeffs (f.f u) front) (arithmeticCoeffs v)=0 →
        f.f (rearA16Pairs front y l u n d).1=0) ∧
    (causalP z (causalPhaseCoeffs (f.f u) front) (arithmeticCoeffs v)=0 →
        f.f (rearA16Pairs front y l u n d).2=0) := by
  obtain ⟨rq,rp⟩ := rearA16_pairs_raw f front y l u n d hy
  let H := fun i=>f.f ((if front then ghostBank false u else simpleZBank) i)
  let B := fun i=>f.f (rearA16Bank n d i)
  let i := ringProgram (RingHom.id K)
  have h (j : Fin 3) : i.f (H j)=2*causalPhaseCoeffs (f.f u) front j :=
    simpleFrontBank_read f front u j
  have k (j : Fin 3) : i.f (B j)=(2*(f.f d)^3)*arithmeticCoeffs v j :=
    rearA16Bank_scaled f n d v hv j
  have qq := ghostPairTapeQ_read i z H B 2 (2*(f.f d)^3) _ _ h k
  have pp := ghostPairTapeP_read i z H B 2 (2*(f.f d)^3) _ _ h k
  change ghostPairTapeQ z H B=5040*36*(2*(2*(f.f d)^3))*
      causalQ z (causalPhaseCoeffs (f.f u) front) (arithmeticCoeffs v) at qq
  change ghostPairTapeP z H B=5040^3*36*(2*(2*(f.f d)^3))^3*
      causalP z (causalPhaseCoeffs (f.f u) front) (arithmeticCoeffs v) at pp
  constructor
  · intro hq
    rw [rq,qq,hq,mul_zero,mul_zero]
  · intro hp
    rw [rp,pp,hp,mul_zero,mul_zero]

#print axioms rearA16_pairs_zero
end
end RKResearch.Certified.MixedResidue.AAFour
end
