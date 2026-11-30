module
public import SDIRKSevenAAOneExceptionalResidueSound
public import SDIRKSevenAAFractionalNormIngress
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open TowerVector Polynomial
open scoped Matrix

noncomputable section
set_option linter.style.haveILetI false
local instance : Fact (1<(11:Nat)) := ⟨by decide⟩
local instance : Arithmetic Nat := mod11ExceptionScalar
local instance : Arithmetic ExcMod11 := ringArith ExcMod11
local instance (t : Bool) : Arithmetic (ExcVV t) := exceptionVArith t
local instance (t : Bool) : Arithmetic (ExcVR t) := ringArith (ExcVR t)

variable {K : Type} [Field K] [CharZero K]

private theorem quotientNontrivial {R : Type*} [CommRing R] [Nontrivial R]
    {q : R[X]} {n : ℕ} (m : q.Monic) (d : q.natDegree=n) (h : 0<n) :
    Nontrivial (MonicQuotient.Q q) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h
  exact (MonicQuotient.basis m d).equivFun.symm.injective.nontrivial

theorem exceptionFColumn_eval {R : Type*} [CommRing R] (two : Bool) (v : R) :
    (finitePolynomial (fun i : Fin (exceptionVDim two+2)=>(exceptionFInt two i:R))).eval v =
      exceptionReadV v (exceptionExact two).f := by
  rw [←eval₂_id,finitePolynomial_eval₂]
  simp only [RingHom.id_apply]
  apply paddedEval_any _ v (fun i : Int=>(i:R)) 0 (by simp)
  cases two <;> decide

theorem exceptionBiv_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A→+*B) (v z : A) (rows : BivCoeff) :
    f (coeffBiv v z rows)=coeffBiv (f v) (f z) rows := by
  simp only [coeffBivMap_apply]
  change f (ure (ure (fun n:Int=>(n:A)) v) z rows)=
    ure (ure (fun n:Int=>(n:B)) (f v)) (f z) rows
  simp_rw [ure_map_hom,map_intCast]

theorem exceptionZCols_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A→+*B) (v : A) (t : BivCoeff) (i : Fin 5) :
    f (exceptionZReadCols v t i)=exceptionZReadCols (f v) t i :=
  exceptionReadV_map f v _

def exceptionRankAt {A : Type*} [CommRing A] (two rear : Bool) (z v : A) : A :=
  if rear then exceptionRank z v (exceptionFixedCast two) else
    exceptionRank z (exceptionFixedCast two) v

theorem exceptionRankAt_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A→+*B) (two rear : Bool) (z v : A) :
    f (exceptionRankAt two rear z v)=exceptionRankAt two rear (f z) (f v) := by
  cases rear <;> simp [exceptionRankAt,exceptionRank_map,exceptionFixedCast]

omit [CharZero K] in
private theorem excColumn_link {A B : Type} [CommRing A] [CommRing B]
    (e : A→+*K) (r : A→+*B) {v : K} {vr : B}
    (l : JointFraction e r v vr) (t : BivCoeff) (i : Fin 5) :
    JointFraction e r (exceptionZReadCols v t i) (exceptionZReadCols vr t i) := by
  let c : JointFraction e r (0:K) (0:B) := by simpa using JointFraction.integer e r 0
  exact jointFraction_natural₃ (fun v _ _=>exceptionZReadCols v t i) e r
    (fun f v _ _=>exceptionZCols_map f v t i) v 0 0 vr 0 0 l c c

def exceptionGenerators {A : Type*} [CommRing A] (two rear : Bool) (z v : A) (i : Bool) : A :=
  if i then exceptionRankAt two rear z v else coeffBiv v z (exceptionExact two).d

theorem exceptionGenerators_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A→+*B) (two rear : Bool) (z v : A) (i : Bool) :
    f (exceptionGenerators two rear z v i)=exceptionGenerators two rear (f z) (f v) i := by
  cases i <;> simp [exceptionGenerators,exceptionRankAt_map,exceptionBiv_map]

theorem exception_residue_ideal (two rear : Bool) (c : AAExcResidueFacts two) :
    Ideal.span (Set.range (exceptionGenerators two rear (excZRoot two) (excVZ two)))=⊤ := by
  let I := Ideal.span (Set.range (exceptionGenerators two rear (excZRoot two) (excVZ two)))
  have a : coeffBiv (excVZ two) (excZRoot two) (exceptionExact two).d∈I := Ideal.subset_span ⟨false,rfl⟩
  have b : exceptionResidueN two rear∈I := Ideal.subset_span ⟨true,rfl⟩
  obtain ⟨d,n,h⟩ := c.units rear
  apply (Ideal.eq_top_iff_one I).mpr
  rw [←h,mul_comm _ d,mul_comm _ n]
  exact I.add_mem (I.mul_mem_left d a) (I.mul_mem_left n b)

set_option maxHeartbeats 3500000 in
/-- The exact characteristic-zero point uses linked fractions after
each leading normalization. The compatible finite free bases have
sizes (63,4) or (51,4). -/
theorem no_AAOneExceptionSpectral_of_residue {two rear : Bool} {z v : K}
    (c : AAExcResidueFacts two) (p : AAOneExceptionSpectral two rear z v) : False := by
  let t := exceptionExact two
  let n := exceptionVDim two+1
  let e := Int.castRingHom K
  let r := Int.castRingHom ExcMod11
  let a := fun i : Fin (n+1)=>(exceptionFInt two i:K)
  let b := fun i : Fin (n+1)=>excMod11Read.f (exceptionFNat two i)
  let iV := excMod11Read.f (exceptionFInvN two)
  have n0 : 0<n := by omega
  have iv : iV*b (Fin.last n)=1 := by cases two <;> decide
  have bv (i : Fin (n+1)) : JointFraction e r (a i) (b i) := by
    have h : b i=(exceptionFInt two i:ExcMod11) := by
      change ((fromInt 11 (exceptionFInt two i):Nat):ExcMod11)=_
      exact cast_fromInt (RingHom.id ExcMod11) (by decide) _
    rw [h]
    exact JointFraction.integer e r (exceptionFInt two i)
  have hv : (finitePolynomial a).eval v=0 :=
    (exceptionFColumn_eval two v).trans p.f
  let vs := FractionalRootStage.of_coefficients e r v a b iV iv bv hv
  let ev := vs.exactMap n0
  let rv := vs.residueMap n0
  have vl : JointFraction ev rv v (excVRoot two) := vs.root_link n0
  let q := fun i : Fin 5=>(exceptionVRRead two).f (exceptionQColV two i)
  have iq : exceptionQInv two*q (Fin.last 4)=1 := by
    change exceptionQInv two*(exceptionVRRead two).f (exceptionQColV two (Fin.last 4))=1
    rw [exceptionQColV_read]; exact c.lead
  have bz (i : Fin 5) : JointFraction ev rv (exceptionZReadCols v t.q i) (q i) := by
    change JointFraction ev rv (exceptionZReadCols v t.q i)
      ((exceptionVRRead two).f (exceptionQColV two i))
    rw [exceptionQColV_read]
    exact excColumn_link ev rv vl t.q i
  have hz : (finitePolynomial (exceptionZReadCols v t.q)).eval z=0 := by
    rw [←eval₂_id,finitePolynomial_eval₂]
    change evalCoeffs (exceptionZReadCols v t.q) z=0
    have l : t.q.length≤5 := by cases two <;> decide
    rw [exceptionZCols_read v z t.q l]
    exact p.q
  let zs := FractionalRootStage.of_coefficients ev rv z (exceptionZReadCols v t.q) q
    (exceptionQInv two) iq bz hz
  let ez := zs.exactMap (by decide : 0<4)
  let rz := zs.residueMap (by decide : 0<4)
  have zb : JointFraction ez rz z (excZRoot two) := zs.root_link (by decide)
  have vb : JointFraction ez rz v (excVZ two) := zs.old_link (by decide) vl
  have vm := finiteMonic_monic b iV iv
  have vd := finiteMonic_degree b iV iv
  letI : Nontrivial (ExcVR two) := quotientNontrivial vm vd n0
  letI : Nontrivial vs.Exact :=
    quotientNontrivial (scaledMonicRoot_monic vs.integral n) (scaledMonicRoot_degree vs.integral n) n0
  have zm := finiteMonic_monic q (exceptionQInv two) iq
  have zd := finiteMonic_degree q (exceptionQInv two) iq
  let bV := vs.exactBasis
  let cV := vs.residueBasis vm vd
  let bZ := zs.exactBasis
  let cZ := zs.residueBasis zm zd
  have vco : Compatible r rv bV cV := vs.compatible n0 vm vd
  have zco : Compatible rv rz bZ cZ := zs.compatible (by decide) zm zd
  have baseR (i : ℤ) : rv (algebraMap ℤ vs.Exact i)=algebraMap ExcMod11 (ExcVR two) (r i) :=
    vs.residueMap_scalar n0 i
  have co : Compatible r rz (bV.smulTower bZ) (cV.smulTower cZ) :=
    compatible_smulTower r rv rz bV cV bZ cZ baseR (zs.residueMap_scalar (by decide)) vco zco
  have baseE (i : ℤ) : ez (algebraMap ℤ zs.Exact i)=e i := by
    rw [IsScalarTower.algebraMap_apply ℤ vs.Exact zs.Exact,zs.exactMap_scalar,vs.exactMap_scalar]
  apply no_common_zero_of_jointFraction_span_top r rz e ez (bV.smulTower bZ) (cV.smulTower cZ)
    ZMod.intCast_surjective co baseE Int.cast_injective _ (exception_residue_ideal two rear c)
  intro i
  let zero : JointFraction ez rz (0:K) (0:ExcZR two) := by simpa using JointFraction.integer ez rz 0
  have link := jointFraction_natural₃
    (fun z v _=>exceptionGenerators two rear z v i) ez rz
    (fun f z v _=>exceptionGenerators_map f two rear z v i)
    z v 0 (excZRoot two) (excVZ two) 0 zb vb zero
  have g : exceptionGenerators two rear z v i=0 := by
    cases i
    · exact p.d
    · have a : (exceptionFixedCast two:K)=excGap two := by
        cases two <;> norm_num [exceptionFixedCast,excGap,exceptionExact,exceptionExact1,exceptionExact2]
      cases rear <;> simpa only [exceptionGenerators,exceptionRankAt,excU,excV,a,↓reduceIte,
        Bool.false_eq_true] using p.rank
  rw [g] at link
  exact link

theorem no_AA_one_exceptional_of_replays {two rear : Bool} {z v : K}
    (p : exceptionProjectionPassed (exceptionExact two)=true)
    (r : exceptionResiduePassed two=true) (h : AAOneExceptionPoint two rear z v) : False :=
  no_AAOneExceptionSpectral_of_residue (exceptionResidue_sound two r) (oneException_spectral_of_point p h)

#print axioms no_AAOneExceptionSpectral_of_residue
#print axioms no_AA_one_exceptional_of_replays

end
end RKResearch.Certified.MixedResidue.AAFour
end
