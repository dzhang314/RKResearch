module

public import SDIRKSevenAAFourSpecialProjection
public import SDIRKSevenConcreteMixedQuotient
public import SDIRKSevenAAFourProgramMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section

private theorem input_low_length (i : Fin 4) :
    (fourData i).low.length=(fourData i).degree := by fin_cases i <;> decide

private theorem input_degree_pos (i : Fin 4) : 2≤(fourData i).degree := by
  fin_cases i <;> decide

private theorem input_lead_ne_zero (i : Fin 4) : (fourData i).lead≠0 := by
  fin_cases i <;> decide

private theorem scale_length (L : Int) (a : List Int) :
    (scaledLow L a).length=a.length := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [scaledLow,ih]

private theorem config_width (i : Fin 4) : (fourCfg i).width=(fourData i).degree := by
  fin_cases i <;> decide

private theorem degree_of_int_list (a : List Int) :
    (intPolynomial a).natDegree≤a.length-1 := by
  induction a with
  | nil => simp [intPolynomial]
  | cons c a ih =>
    cases a with
    | nil => simp [intPolynomial]
    | cons d a =>
      change (C c+X*intPolynomial (d::a)).natDegree≤(c::d::a).length-1
      apply (natDegree_add_le _ _).trans (max_le _ _)
      · simp
      · have m : ((X:ℤ[X])*intPolynomial (d::a)).natDegree≤
            (X:ℤ[X]).natDegree+(intPolynomial (d::a)).natDegree := natDegree_mul_le
        simp only [List.length_cons,natDegree_X] at ih m ⊢
        omega

def fourPoly (i : Fin 4) : ℤ[X] :=
  X^(fourData i).degree-intPolynomial (scaledLow (fourData i).lead (fourData i).low)

theorem fourPoly_monic (i : Fin 4) : (fourPoly i).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  have p := degree_of_int_list (scaledLow (fourData i).lead (fourData i).low)
  rw [scale_length,input_low_length] at p
  exact_mod_cast p.trans_lt (by have h := input_degree_pos i; omega)

private theorem int_horner_eval {R : Type*} [CommRing R] (a : List Int) (z : R) :
    (intPolynomial a).eval₂ (Int.castRingHom R) z=aaIntHorner z a := by
  induction a with
  | nil => simp [intPolynomial,aaIntHorner]
  | cons c a ih =>
    change (C c+X*intPolynomial a).eval₂ (Int.castRingHom R) z=(c:R)+z*aaIntHorner z a
    simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,ih] <;> rfl

private theorem scale_horner {R : Type*} [CommRing R] (L : Int) (z : R) (a : List Int) :
    aaIntHorner ((L:R)*z) (scaledLow L a)= -((L:R)^(a.length-1)*aaIntHorner z a) := by
  induction a with
  | nil => simp [aaIntHorner,scaledLow]
  | cons c a ih =>
    cases a with
    | nil => simp [aaIntHorner,scaledLow]
    | cons d a =>
      change ((-c*L^(d::a).length:Int):R)+((L:R)*z)*aaIntHorner ((L:R)*z) (scaledLow L (d::a)) =
        -((L:R)^((c::d::a).length-1)*((c:R)+z*aaIntHorner z (d::a)))
      rw [ih]
      simp only [Int.cast_mul,Int.cast_neg,Int.cast_pow,List.length_cons,Nat.add_sub_cancel,pow_succ]
      ring

theorem fourPoly_eval {K : Type*} [Field K] [CharZero K] (i : Fin 4) (z : K) :
    (fourPoly i).eval₂ (Int.castRingHom K) (((fourData i).lead:K)*z)=
      ((fourData i).lead:K)^((fourData i).degree-1)*aaFourHorizon i z := by
  rw [fourPoly,eval₂_sub,eval₂_X_pow,int_horner_eval,scale_horner,input_low_length]
  let L := ((fourData i).lead:K)
  let n := (fourData i).degree
  have e : n=(n-1)+1 := by have h := input_degree_pos i; change 2≤n at h; omega
  have power : L^n=L^(n-1)*L := by
    conv_lhs => rw [e]
    rw [pow_succ]
  change (L*z)^n- -(L^(n-1)*aaIntHorner z (fourData i).low)=
    L^(n-1)*(L*z^n+aaIntHorner z (fourData i).low)
  rw [mul_pow,power]
  ring

abbrev FourIntegral (i : Fin 4) := MonicQuotient.Q (fourPoly i)
abbrev FourResidue (i : Fin 4) := MonicQuotient.Q ((fourPoly i).map rho)

def fourRed (i : Fin 4) : FourIntegral i→+*FourResidue i := MonicQuotient.red (fourPoly i) rho

def fourResidueRoot (i : Fin 4) : FourResidue i := MonicQuotient.root ((fourPoly i).map rho)

private theorem read_int_list {R : Type*} [CommRing R] (φ : ZMod 13→+*R) (y : R)
    (a : List Int) :
    read y (a.map (fromInt 13))=(intPolynomial a).eval₂ (φ.comp rho) y := by
  induction a with
  | nil => simp [read,intPolynomial]
  | cons c a ih =>
    change ((fromInt 13 c:Nat):R)+y*read y (a.map (fromInt 13))=
      (C c+X*intPolynomial a).eval₂ (φ.comp rho) y
    rw [cast_fromInt φ (by decide : 0<13),ih]
    simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,RingHom.comp_apply]
    change (c:R)+_=φ (c:ZMod 13)+_
    rw [map_intCast]

def fourSound (i : Fin 4) : SoundConfig (fourCfg i) (fourResidueRoot i) where
  scalar := algebraMap (ZMod 13) (FourResidue i)
  prime_pos := by change 0<13; decide
  width_ge_two := by rw [config_width]; exact input_degree_pos i
  rel_len := by
    rw [config_width]
    change ((scaledLow (fourData i).lead (fourData i).low).map (fromInt 13)).length≤(fourData i).degree
    rw [List.length_map,scale_length,input_low_length]
  rel_val := by
    rw [config_width]
    let y := fourResidueRoot i
    change read y ((scaledLow (fourData i).lead (fourData i).low).map (fromInt 13))=
      y^(fourData i).degree
    let φ := algebraMap (ZMod 13) (FourResidue i)
    rw [read_int_list φ]
    have e : (fourPoly i).eval₂ (φ.comp rho) y=0 := by
      rw [←eval₂_map,show y=MonicQuotient.root ((fourPoly i).map rho) from rfl,
        MonicQuotient.eval₂_root,MonicQuotient.mk_self]
    simp only [fourPoly,eval₂_sub,eval₂_X_pow] at e
    exact (sub_eq_zero.mp e).symm

variable {K : Type*} [Field K] [CharZero K]

theorem root_hinge (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) :
    (fourPoly i).eval₂ (Int.castRingHom K) (((fourData i).lead:K)*z)=0 := by
  rw [fourPoly_eval,h,mul_zero]

def fourEv (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) : FourIntegral i→+*K :=
  MonicQuotient.ev (fourPoly i) (Int.castRingHom K) (((fourData i).lead:K)*z) (root_hinge i z h)

theorem fourUnitDetect (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) (a : FourIntegral i)
    (unit : IsUnit (fourRed i a)) : fourEv i z h a≠0 := by
  letI : Fact (1 < (13:Nat)) := ⟨by decide⟩
  exact MonicQuotient.detect (fourPoly_monic i) rho ZMod.intCast_surjective (Int.castRingHom K)
    Int.cast_injective (((fourData i).lead:K)*z) (root_hinge i z h) a unit

abbrev FourLifted (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) :=
  Lifted (fourCfg i) (fourResidueRoot i) (fourEv i z h) (fourRed i)

theorem root_fraction (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) :
    JointFraction (fourEv i z h) (fourRed i) (((fourData i).lead:K)*z) (fourResidueRoot i) := by
  simpa only [fourEv,fourRed,fourResidueRoot,MonicQuotient.ev_root,MonicQuotient.red_root] using
    JointFraction.point (fourEv i z h) (fourRed i) (MonicQuotient.root (fourPoly i))

def fourStart (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) : FourLifted i z h :=
  liftedMul (fourSound i) _ _
    (liftedRoot (fourSound i) _ _ (((fourData i).lead:K)*z) (root_fraction i z h))
    (liftedInv (fourSound i) _ _ (fourUnitDetect i z h) (liftedInt (fourSound i) _ _ (fourData i).lead))

theorem fourStart_exact (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) :
    (fourStart i z h).exact=z := by
  have nz : ((fourData i).lead:K)≠0 := Int.cast_ne_zero.mpr (input_lead_ne_zero i)
  change (((fourData i).lead:K)*z)*(((fourData i).lead:K)⁻¹)=z
  rw [mul_right_comm,mul_inv_cancel₀ nz,one_mul]

def fourLift (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) : FourLifted i z h×FourLifted i z h :=
  @fourGates _ (liftedOps (fourSound i) _ _ (fourUnitDetect i z h))
    (liftedInt (fourSound i) _ _ (fourData i).tag) (fourStart i z h)

theorem fourLift_exact (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) :
    ((fourLift i z h).1.exact,(fourLift i z h).2.exact)=@fourGates K (fieldOps K) (aaFourTag i) z := by
  letI : Arithmetic (FourLifted i z h) := liftedOps (fourSound i) _ _ (fourUnitDetect i z h)
  letI : Arithmetic K := fieldOps K
  let H : ProgramMap (FourLifted i z h) K :=
    ⟨Lifted.exact,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  have e := fourGates_map H (liftedInt (fourSound i) _ _ (fourData i).tag) (fourStart i z h)
  change _ = fourGates (aaFourTag i) (fourStart i z h).exact at e
  rw [fourStart_exact i z h] at e
  exact e

theorem fourLift_finite (i : Fin 4) (z : K) (h : aaFourHorizon i z=0) :
    ((fourLift i z h).1.finite,(fourLift i z h).2.finite)=vFour i := by
  letI : Arithmetic (FourLifted i z h) := liftedOps (fourSound i) _ _ (fourUnitDetect i z h)
  letI : Arithmetic Value := vOps (fourCfg i)
  let H : ProgramMap (FourLifted i z h) Value :=
    ⟨Lifted.finite,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  exact fourGates_map H (liftedInt (fourSound i) _ _ (fourData i).tag) (fourStart i z h)

theorem actual_four_gate_units (receipt : fourPassed=true) (i : Fin 4) (z : K)
    (h : aaFourHorizon i z=0) :
    let out := @fourGates K (fieldOps K) (aaFourTag i) z
    out.1≠0 ∧ out.2≠0 := by
  have mem : i∈([0,1,2,3] : List (Fin 4)) := by fin_cases i <;> decide
  have pass := List.all_eq_true.mp receipt i mem
  have hp : (vInv (fourCfg i) (vFour i).1).passed=true ∧
    (vInv (fourCfg i) (vFour i).2).passed=true := by
    simpa only [fourPassOne,Bool.and_eq_true] using pass
  rw [←fourLift_finite i z h] at hp
  rw [←fourLift_exact i z h]
  exact ⟨exact_ne_zero_of_inverse_verified (fourSound i) _ _ (fourUnitDetect i z h) _ hp.1,
    exact_ne_zero_of_inverse_verified (fourSound i) _ _ (fourUnitDetect i z h) _ hp.2⟩

#print axioms fourPoly_eval
#print axioms actual_four_gate_units

end
end RKResearch.Certified.MixedResidue.AAFour
end
