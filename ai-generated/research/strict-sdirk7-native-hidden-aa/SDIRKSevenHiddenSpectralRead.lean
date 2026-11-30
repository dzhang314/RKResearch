module
public import SDIRKSevenHiddenSpectralProgram
public import SDIRKSevenHiddenSimpleSound
public import SDIRKSevenHiddenCenterContact
public import SDIRKSevenSparseDetTape
public import SDIRKSevenFiniteListEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.Certified.CoefficientResultant
open scoped Matrix BigOperators

noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic HiddenAlpha := hiddenAlphaArith
local instance : Arithmetic HiddenBeta := hiddenBetaArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

section Tape
variable {A : Type*} [Arithmetic A] (f : ProgramMap A K)

theorem hiddenC1C2_vanishing {z a b v : A} {m c : K}
    (rb : f.f b=((f.f a)^2-8*f.f a-8)*m)
    (h : ScalarCrossContacts (f.f z) m c (arithmeticCoeffs (f.f a/4)) (arithmeticCoeffs (f.f v)))
    (nz : f.f z≠0) :
    f.f (ghostPairTapeQ z (ghostBank true a) (ghostBank false v))=0 ∧
    f.f (hiddenSimpleC1 z a b (ghostBank true a) (ghostBank false v))=0 ∧
    f.f (hiddenC2Tape z a b (ghostBank true a) (ghostBank false v))=0 := by
  let H := ghostBank true a
  let B := ghostBank false v
  let U := arithmeticCoeffs (f.f a/4)
  let V := arithmeticCoeffs (f.f v)
  have F (i) : f.f (H i)=128*U i := ghostBank_read f true a i
  have R (i) : f.f (B i)=2*V i := ghostBank_read f false v i
  have uq (i : Fin 4) : f.f (ghostAdvance H i)=(6*128)*causalAdvance U i := by
    rw [ghostAdvance_read f]
    simp_rw [F,causalAdvance_scale]
    ring
  have vq (i : Fin 4) : f.f (ghostAdvance B i)=12*causalAdvance V i := by
    rw [ghostAdvance_read f]
    simp_rw [R,causalAdvance_scale]
    ring
  have s (j : Nat) (hj : j<3) : f.f (ghostBeta z H B j)=
      5040*256*betaCross (f.f z) U V j := by
    rw [ghostBeta_read f (by decide) (by decide) _ _ _ _ hj]
    simp_rw [F,R,betaCross_scale]
    ring
  have t (j : Nat) (hj : j<3) : f.f (ghostBeta z H (ghostAdvance B) j)=
      5040*(128*12)*betaCross (f.f z) U (causalAdvance V) j := by
    rw [ghostBeta_read f (by decide) (by decide) _ _ _ _ hj]
    simp_rw [F,vq,betaCross_scale]
    ring
  have n : f.f (ghostBeta z (ghostAdvance H) B 1)=5040*(128*12)*causalM (f.f z) U V := by
    rw [ghostBeta_read f (by decide) (by decide) _ _ _ _ (by decide)]
    simp_rw [uq,R,betaCross_scale]
    unfold causalM
    ring
  constructor
  · rw [ghostPairTapeQ_read f z H B 128 2 U V F R,h.nn,mul_zero]
  constructor
  · change f.f (hiddenSimpleC1 z a b H B)=0
    simp only [hiddenSimpleC1,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,
      hiddenALeader_read,t 0 (by decide),t 1 (by decide),rb]
    have l := h.xn
    unfold causalT causalL at l
    linear_combination (5040*(128*12)*(f.f a^2-8*f.f a-8))*l
  · change f.f (hiddenC2Tape z a b H B)=0
    simp only [hiddenC2Tape,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,
      hiddenALeader_read,t 0 (by decide),n,s 0 (by decide),s 1 (by decide),s 2 (by decide),rb]
    have m := h.hiddenCenter nz
    unfold hiddenPhysicalCenterContact causalT at m
    linear_combination (5040^2*256*(128*12)*(f.f a^2-8*f.f a-8))*m

end Tape

private theorem hiddenATapes_vanish {z u v a c : K}
    (nz : z≠0) (ct : ScalarCrossContacts z a c (arithmeticCoeffs u) (arithmeticCoeffs v)) :
    let α := 4*u
    let β := (α^2-8*α-8)*a
    ∀ (hα : α^3-12*α^2+12*α+32=0) (hβ : HiddenQuadratic α β),
      let Z := coeffListMap (hiddenBRead α β hα hβ) z
      coeffEval Z.f v hiddenATapes.1=0 ∧ coeffEval Z.f v hiddenATapes.2.1=0 ∧
        coeffEval Z.f v hiddenATapes.2.2=0 := by
  intro α β hα hβ
  let g := hiddenBRead α β hα hβ
  let Z := coeffListMap g z
  let V := coeffListMap Z v
  let zz : HiddenV := [[numR 0,numR 1]]
  let vv : HiddenV := [[],[numR 1]]
  let aa : HiddenV := [[gConst hiddenAlphaRoot]]
  let bb : HiddenV := [[hiddenBetaRoot]]
  have zr : V.f zz=z := (ghostListRead_const Z v _).trans (ghostListRead_root g z)
  have vr : V.f vv=v := by
    have one : Z.f [numR 1]=1 := by
      change coeffEval g.f z [numR 1]=1
      simp [coeffEval,ProgramMap.num,native_num]
    change Z.f []+v*(Z.f [numR 1]+v*0)=v
    rw [show Z.f []=0 from rfl,one]
    ring
  have ar : V.f aa=α := (ghostListRead_const Z v _).trans
    ((ghostListRead_const g z _).trans (hiddenBRead_a α β hα hβ))
  have br : V.f bb=β := (ghostListRead_const Z v _).trans
    ((ghostListRead_const g z _).trans (hiddenBRead_root α β hα hβ))
  have ar4 : V.f aa/4=u := by rw [ar]; dsimp [α]; ring
  have cv := ct
  rw [←zr,←ar4,←vr] at cv
  have bv : V.f bb=(V.f aa^2-8*V.f aa-8)*a := by rw [br,ar]
  have uz : V.f zz≠0 := zr ▸ nz
  obtain ⟨q,c1,c2⟩ := hiddenC1C2_vanishing V bv cv uz
  change V.f hiddenATapes.1=0 at q
  change V.f hiddenATapes.2.1=0 at c1
  change V.f hiddenATapes.2.2=0 at c2
  exact ⟨q,c1,c2⟩

attribute [local irreducible] hiddenATapes hiddenTapeProjection

set_option maxHeartbeats 600000 in
theorem hiddenTapeProjection_vanish {z u v a c : K}
    (hl : hiddenSpectralVLengths=true)
    (nz : z≠0) (ct : ScalarCrossContacts z a c (arithmeticCoeffs u) (arithmeticCoeffs v)) :
    let α := 4*u
    let β := (α^2-8*α-8)*a
    ∀ (hα : α^3-12*α^2+12*α+32=0) (hβ : HiddenQuadratic α β) (r : Bool),
      coeffEval (hiddenBRead α β hα hβ).f z (hiddenTapeProjection r)=0 := by
  intro α β hα hβ r
  let g := hiddenBRead α β hα hβ
  let Z := coeffListMap g z
  obtain ⟨q,c1,c2⟩ := hiddenATapes_vanish nz ct hα hβ
  simp only [hiddenSpectralVLengths,Bool.and_eq_true,decide_eq_true_eq] at hl
  have ofV (a : HiddenV) (n : Nat) (cap : a.length≤n) :
      coeffEval Z.f v a=∑ i : Fin n, Z.f (hiddenVAt a i.val)*v^i.val :=
    coeffEval_fin_getD Z.f [] rfl v a n cap
  have Q : evalCoeffs (fun i : Fin (3+1)=>Z.f (hiddenVAt hiddenATapes.1 i.val)) v=0 :=
    (ofV _ _ hl.1.1).symm.trans q
  have pr (a : HiddenZ) (h : hiddenZZero a=true) : Z.f a=0 :=
    coeffEval_of_zero g.f z a hiddenBetaZero h (hiddenBRead_zero α β hα hβ)
  let Qc : Fin (3+1)→HiddenZ := fun i=>hiddenVAt hiddenATapes.1 i.val
  let Ic : Fin (3+1)→HiddenZ := fun i=>hiddenVAt hiddenATapes.2.1 i.val
  let IIc : Fin (6+1)→HiddenZ := fun i=>hiddenVAt hiddenATapes.2.2 i.val
  have cut {m : Nat} (p : Fin (m+1)→HiddenZ)
      (hp : evalCoeffs (fun i=>Z.f (p i)) v=0) : Z.f (tapeResultant hiddenZZero Qc p)=0 :=
    (tapeResultant_read Z _ pr Qc p).trans
      (fixedResultant_eq_zero_of_common_root _ _ (by omega) v Q hp)
  have f₀ : hiddenTapeProjection false=tapeResultant hiddenZZero Qc Ic := by unfold hiddenTapeProjection; rfl
  have f₁ : hiddenTapeProjection true=tapeResultant hiddenZZero Qc IIc := by unfold hiddenTapeProjection; rfl
  cases r
  · rw [f₀]
    have E1 : evalCoeffs (fun i : Fin (3+1)=>Z.f (Ic i)) v=0 := by
      change (∑ i : Fin 4,Z.f (hiddenVAt hiddenATapes.2.1 i.val)*v^i.val)=0
      rw [←ofV hiddenATapes.2.1 4 hl.1.2]
      exact c1
    exact cut Ic E1
  · rw [f₁]
    have E2 : evalCoeffs (fun i : Fin (6+1)=>Z.f (IIc i)) v=0 := by
      change (∑ i : Fin 7,Z.f (hiddenVAt hiddenATapes.2.2 i.val)*v^i.val)=0
      rw [←ofV hiddenATapes.2.2 7 hl.2]
      exact c2
    exact cut IIc E2

#print axioms hiddenTapeProjection_vanish
end
end RKResearch.Certified.MixedResidue.AAFour
end
