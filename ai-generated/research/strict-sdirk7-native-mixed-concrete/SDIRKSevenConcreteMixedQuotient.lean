module

public import SDIRKSevenMonicQuotient
public import SDIRKSevenResidueSound
public import SDIRKSevenProgramMorphism
public import SDIRKSevenMixedProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Literal degree-thirty integral quotient and compatible residue evaluation -/
namespace RKResearch.Certified.MixedResidue

open Polynomial
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped BigOperators

noncomputable section

set_option linter.style.haveILetI false

def intPolynomial (xs : List Int) : ℤ[X] :=
  xs.foldr (fun c p=>C c+X*p) 0

private theorem degree_intPolynomial (a : List Int) :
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

def monicFactor : ℤ[X] := X^30-intPolynomial monicLow

theorem monicFactor_monic : monicFactor.Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  exact_mod_cast (degree_intPolynomial monicLow).trans_lt (by decide : monicLow.length-1<30)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 4096 in
theorem monicFactor_eval {K : Type*} [Field K] [CharZero K] (z : K) :
    monicFactor.eval₂ (Int.castRingHom K) (11*z)=11^29*mixedFactor30 z := by
  norm_num [monicFactor,intPolynomial,monicLow,mixedFactor30,mixedFactor30Coeffs,List.foldr,
    eval₂_sub,eval₂_X_pow,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_zero]
  ring

def rho : ℤ→+*ZMod 13 := Int.castRingHom (ZMod 13)

abbrev Integral := MonicQuotient.Q monicFactor
abbrev Residue := MonicQuotient.Q (monicFactor.map rho)

def reduction : Integral→+*Residue := MonicQuotient.red monicFactor rho

def residueRoot : Residue := MonicQuotient.root (monicFactor.map rho)

private theorem read_intPolynomial {B : Type*} [CommRing B] {p : Nat} (hp : 0<p)
    (φ : ZMod p→+*B) (y : B) (l : List Int) :
    read y (l.map (fromInt p))=(intPolynomial l).eval₂ (φ.comp (Int.castRingHom (ZMod p))) y := by
  induction l with
  | nil => simp [read,intPolynomial]
  | cons c l ih =>
    change ((fromInt p c : Nat):B)+y * read y (List.map (fromInt p) l)=
      (C c+X*intPolynomial l).eval₂ (φ.comp (Int.castRingHom (ZMod p))) y
    rw [cast_fromInt φ hp,ih]
    simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,RingHom.comp_apply]
    change (c:B)+_=φ (c:ZMod p)+_
    rw [map_intCast]

def residueConfig : SoundConfig cfg13 residueRoot where
  scalar := algebraMap (ZMod 13) Residue
  prime_pos := by decide
  width_ge_two := by decide
  rel_len := by decide
  rel_val := by
    change read residueRoot (monicLow.map (fromInt 13))=residueRoot^30
    have e : monicFactor.eval₂ ((algebraMap (ZMod 13) Residue).comp rho) residueRoot=0 := by
      rw [←eval₂_map,show residueRoot=MonicQuotient.root (monicFactor.map rho) from rfl,
        MonicQuotient.eval₂_root,MonicQuotient.mk_self]
    rw [read_intPolynomial (by decide : 0<13) (algebraMap (ZMod 13) Residue)]
    have ee : residueRoot^30-(intPolynomial monicLow).eval₂
        ((algebraMap (ZMod 13) Residue).comp rho) residueRoot=0 := by
      simpa only [monicFactor,eval₂_sub,eval₂_X_pow] using e
    exact (sub_eq_zero.mp ee).symm

variable {K : Type*} [Field K] [CharZero K]

theorem hinge (z : K) (h : mixedFactor30 z=0) :
    monicFactor.eval₂ (Int.castRingHom K) (11*z)=0 := by
  rw [monicFactor_eval,h,mul_zero]

def evaluate (z : K) (h : mixedFactor30 z=0) : Integral→+*K :=
  MonicQuotient.ev monicFactor (Int.castRingHom K) (11*z) (hinge z h)

theorem unitDetect (z : K) (h : mixedFactor30 z=0) (a : Integral)
    (u : IsUnit (reduction a)) : evaluate z h a≠0 := by
  letI : Fact (1 < (13:Nat)) := ⟨by decide⟩
  exact MonicQuotient.detect monicFactor_monic rho ZMod.intCast_surjective (Int.castRingHom K)
    Int.cast_injective (11*z) (hinge z h) a u

theorem rootFraction (z : K) (h : mixedFactor30 z=0) :
    JointFraction (evaluate z h) reduction (11*z) residueRoot := by
  simpa only [evaluate,reduction,residueRoot,MonicQuotient.ev_root,MonicQuotient.red_root] using
    JointFraction.point (evaluate z h) reduction (MonicQuotient.root monicFactor)

abbrev WorkTape (z : K) (h : mixedFactor30 z=0) :=
  Lifted cfg13 residueRoot (evaluate z h) reduction

def tapeStart (z : K) (h : mixedFactor30 z=0) : WorkTape z h :=
  liftedMul residueConfig _ _
    (liftedRoot residueConfig _ _ (11*z) (rootFraction z h))
    (liftedInv residueConfig _ _ (unitDetect z h) (liftedInt residueConfig _ _ 11))

def tapeExact (z : K) (h : mixedFactor30 z=0) : Trio (WorkTape z h) :=
  @gateProgram _ (liftedOps residueConfig _ _ (unitDetect z h)) (tapeStart z h)

theorem tapeStart_exact (z : K) (h : mixedFactor30 z=0) :
    (tapeStart z h).exact=z := by
  change (11*z)*((11:Int):K)⁻¹=z
  norm_num
  field_simp

set_option maxHeartbeats 1500000 in
theorem tapeExact_finite (z : K) (h : mixedFactor30 z=0) :
    ⟨(tapeExact z h).r0.finite,(tapeExact z h).r1.finite,(tapeExact z h).r2.finite⟩ = vGates := by
  letI : Arithmetic (WorkTape z h) := liftedOps residueConfig _ _ (unitDetect z h)
  letI : Arithmetic Value := vOps cfg13
  let M : ProgramMap (WorkTape z h) Value :=
    ⟨Lifted.finite,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  exact ProgramMap.gateProgram_map M (tapeStart z h)

set_option maxHeartbeats 1500000 in
theorem tapeExact_exact (z : K) (h : mixedFactor30 z=0) :
    ⟨(tapeExact z h).r0.exact,(tapeExact z h).r1.exact,(tapeExact z h).r2.exact⟩ =
      @gateProgram K (fieldOps K) z := by
  letI : Arithmetic (WorkTape z h) := liftedOps residueConfig _ _ (unitDetect z h)
  letI : Arithmetic K := fieldOps K
  let M : ProgramMap (WorkTape z h) K :=
    ⟨Lifted.exact,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  have e := ProgramMap.gateProgram_map M (tapeStart z h)
  change _ = @gateProgram K (fieldOps K) (tapeStart z h).exact at e
  rw [tapeStart_exact z h] at e
  exact e

/-- The theorem joining the executable finite tape and its exact field values
has no compiler-specific or additional axiom. -/
theorem literal_tape_nonzero (receipt : allPassed=true) (z : K) (h : mixedFactor30 z=0) :
    let a := @gateProgram K (fieldOps K) z
    a.r0≠0 ∧ a.r1≠0 ∧ a.r2≠0 := by
  let a := tapeExact z h
  rw [←tapeExact_exact z h]
  obtain ⟨⟨g0,g1⟩,g2⟩ : ((vInv cfg13 vGates.r0).passed=true ∧
    (vInv cfg13 vGates.r1).passed=true) ∧ (vInv cfg13 vGates.r2).passed=true := by
    simpa only [allPassed,Bool.and_eq_true] using receipt
  have hf := tapeExact_finite z h
  rw [←hf] at g0 g1 g2
  exact ⟨exact_ne_zero_of_inverse_verified residueConfig _ _ (unitDetect z h) a.r0 g0,
    exact_ne_zero_of_inverse_verified residueConfig _ _ (unitDetect z h) a.r1 g1,
    exact_ne_zero_of_inverse_verified residueConfig _ _ (unitDetect z h) a.r2 g2⟩

#print axioms monicFactor_eval
#print axioms literal_tape_nonzero

end
end RKResearch.Certified.MixedResidue
end
