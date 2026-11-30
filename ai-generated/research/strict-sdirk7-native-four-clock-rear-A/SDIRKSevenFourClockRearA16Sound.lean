module
public import SDIRKSevenFourClockRearA16Contacts
public import SDIRKSevenFourClockRearA16Data
public import SDIRKSevenCausalPseudoSound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
variable {K : Type} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic RAZ := rearA16Ops
local instance (A : Type) [Arithmetic A] : Arithmetic (List A) := listArith A

theorem rearA16PseudoConst_zero {T : Type} [Arithmetic T] (f : ProgramMap T K) (u : K)
    (q p : List T) (q0 : coeffEval f.f u q=0) (p0 : coeffEval f.f u p=0)
    (za : coeffEval f.f u ((fourGPseudoA q p).drop 3)=0)
    (zb : coeffEval f.f u ((fourGPseudoB q p).drop 2)=0) :
    f.f (fourGPseudoConst q p)=0 := by
  let A := fourGPseudoA q p
  let B := fourGPseudoB q p
  have ap : coeffEval f.f u A=0 := causalFixedPseudoRemainder_zero f u p q 9 3 p0 q0
  have bp : coeffEval f.f u B=0 := causalFixedPseudoRemainder_zero f u q A 3 2 q0 ap
  have take (C : List T) (n : Nat) (h : coeffEval f.f u (C.drop n)=0)
      (z : coeffEval f.f u C=0) : coeffEval f.f u (C.take n)=0 := by
    have d := coeffEval_append_shift f.f u (C.take n) (C.drop n)
    rwa [List.take_append_drop,h,mul_zero,add_zero,z,eq_comm] at d
  have ar := take A 3 za ap
  have br := take B 2 zb bp
  rw [coeffEval_fin_getD f.f (numR 0) (map_zero_num f) u _ 3 (List.length_take_le _ _),
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at ar
  rw [coeffEval_fin_getD f.f (numR 0) (map_zero_num f) u _ 2 (List.length_take_le _ _),
    Fin.sum_univ_succ,Fin.sum_univ_succ] at br
  norm_num [List.getElem?_take] at ar br
  change f.f (A[2]?.getD (numR 0)*(B[0]?.getD (numR 0)⇈2) ⊖
    A[1]?.getD (numR 0)*B[0]?.getD (numR 0)*B[1]?.getD (numR 0)+
    A[0]?.getD (numR 0)*(B[1]?.getD (numR 0)⇈2))=0
  simp only [ProgramMap.mul,ProgramMap.add,ProgramMap.sub,ProgramMap.power,native_pow]
  have n : f.f (B[0]?.getD (numR 0))= -u*f.f (B[1]?.getD (numR 0)) := by linear_combination br
  rw [n]
  simp only [subR,sub_eq_add_neg]
  linear_combination (f.f (B[1]?.getD (numR 0)))^2*ar

structure RearA16Replays : Prop where
  norms : rearA16NormGap≠0 ∧ rearA16NormZ≠0 ∧ rearA16NormA≠0
  gap : rearA16Pass rearA16RawGap rearA16WeightGap rearA16NormGap=true
  Z : rearA16Pass rearA16FrontZ rearA16WeightZ rearA16NormZ=true
  tails : rearA16FrontATails=true
  A : rearA16Pass rearA16FrontAConst rearA16WeightA rearA16NormA=true

theorem no_rear_A16_front_Z (e : RearA16Replays) {z u v : K} (h : fourRearAF16 z=0)
    (lin : fourRearARead0 z+v*fourRearARead1 z=0)
    (q : causalQ z (causalPhaseCoeffs u false) (arithmeticCoeffs v)=0) : False := by
  let f := rearA16Read z h
  let y := rearA16Root
  let n := rearA16N y
  let d := rearA16D y
  have ry : f.f y=157*z := rearA16Read_root z h
  have rn : f.f n=f.f d*v := rearA16_actual_gap_read z v h lin
  have rl : f.f (numR 157)=157 := by rw [ProgramMap.num,native_num] <;> norm_num
  have ru : f.f (numR 0)=0 := map_zero_num f
  have qr : f.f rearA16FrontZ=0 := by
    change f.f (rearA16Pairs false y (numR 157) (numR 0) n d).1=0
    apply (rearA16_pairs_zero f false _ _ _ _ _ (by rw [ry,rl]) rn).1
    simpa only [Z_causal_coeffs] using q
  exact rearA16_unit_nonzero z h e.norms.2.1 e.Z qr

theorem rear_A16_front_A_contacts {z u v : K} (h : fourRearAF16 z=0)
    (lin : fourRearARead0 z+v*fourRearARead1 z=0)
    (q : causalQ z (causalPhaseCoeffs u true) (arithmeticCoeffs v)=0)
    (p : causalP z (causalPhaseCoeffs u true) (arithmeticCoeffs v)=0) :
    let f := rearA16Read z h
    let g := coeffListMap f u
    g.f rearA16FrontA.1=0 ∧ g.f rearA16FrontA.2=0 := by
  intro f g
  let y : List RAZ := [rearA16Root]
  let l : List RAZ := numR 157
  let a : List RAZ := [numR 0,numR 1]
  let n : List RAZ := [rearA16N rearA16Root]
  let d : List RAZ := [rearA16RawGap]
  have ry : g.f y=157*z := (ghostListRead_const f u _).trans (rearA16Read_root z h)
  have rl : g.f l=157 := by
    change g.f (numR 157)=157
    rw [ProgramMap.num,native_num] <;> norm_num
  have ru : g.f a=u := ghostListRead_root f u
  have rg : g.f n=g.f d*v := by
    change g.f [rearA16N rearA16Root]=g.f [rearA16RawGap]*v
    rw [ghostListRead_const f u,ghostListRead_const f u]
    exact rearA16_actual_gap_read z v h lin
  have w := rearA16_pairs_zero g true y l a n d (by rw [ry,rl]) rg
  rw [ru] at w
  have eq : rearA16FrontA=rearA16Pairs true y l a n d := rfl
  constructor
  · rw [eq]
    exact w.1 q
  · rw [eq]
    exact w.2 p

theorem no_rear_A16_front_A (e : RearA16Replays) {z u v : K} (h : fourRearAF16 z=0)
    (lin : fourRearARead0 z+v*fourRearARead1 z=0)
    (q : causalQ z (causalPhaseCoeffs u true) (arithmeticCoeffs v)=0)
    (p : causalP z (causalPhaseCoeffs u true) (arithmeticCoeffs v)=0) : False := by
  let f := rearA16Read z h
  let g := coeffListMap f u
  obtain ⟨hq,hp⟩ := rear_A16_front_A_contacts h lin q p
  have t := e.tails
  simp only [rearA16FrontATails,Bool.and_eq_true] at t
  have pa := coeffEval_of_zero f.f u _ _ t.1 (rearA16Read_zero z h)
  have pb := coeffEval_of_zero f.f u _ _ t.2 (rearA16Read_zero z h)
  have rr : f.f rearA16FrontAConst=0 := rearA16PseudoConst_zero f u _ _ hq hp pa pb
  exact rearA16_unit_nonzero z h e.norms.2.2 e.A rr

#print axioms no_rear_A16_front_Z
#print axioms no_rear_A16_front_A
end
end RKResearch.Certified.MixedResidue.AAFour
end
