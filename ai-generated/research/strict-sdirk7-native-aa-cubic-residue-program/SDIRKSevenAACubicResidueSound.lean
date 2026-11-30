module
public import SDIRKSevenAACubicResidueProgram
public import SDIRKSevenNormalizedVectorSound

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open TowerVector (ure ure_cons fill read_fill embedProgram normalPolynomial normalRoot normalizedRead)

noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

theorem cubicQVector_read (a : Spectral101Entry) (i : Fin 4) :
    res101ReadVal a (cubicQVector a i)=aaQColumn (aaFactorActualZ a) (aaFactorS a) i := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  change (res101Read a).f (bihorner (res101Z a) (res101S a) (qCoeffs i))=_
  rw [ProgramMap.bihorner_map (res101Read a),
    show (res101Read a).f (res101S a)=root101 a from res101Read_root a,←ure_bihorner]
  rfl

theorem cubicQLead_sound (a : Spectral101Entry) (w : CubicResidueWitness)
    (ok : cubicQLeadPassed a w=true) :
    res101ReadVal a (cubicQInverse a w)*aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)=1 := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  have e := res101One_sound a (cubicQInverse a w*cubicQVector a (Fin.last 3)) ok
  change (res101Read a).f (cubicQInverse a w*cubicQVector a (Fin.last 3))=1 at e
  rw [(res101Read a).mul] at e
  change res101ReadVal a (cubicQInverse a w)*res101ReadVal a (cubicQVector a (Fin.last 3))=1 at e
  rwa [cubicQVector_read] at e

/-- Native soundness of the *whole* cubic arithmetic, including all
roots or nilpotents of its monic specialization. -/
theorem cubicKUnit_sound (a : Spectral101Entry) (w : CubicResidueWitness)
    (ok : cubicWitnessPassed a w=true) :
    ∃ qInv : AAFactorE a,
      qInv*aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)=1 ∧
      let q := finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) qInv
      let M := MonicQuotient.Q q
      IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) M (aaFactorActualZ a))
        (algebraMap (AAFactorE a) M (aaFactorS a)) (MonicQuotient.root q)) := by
  rw [cubicWitnessPassed,Bool.and_eq_true] at ok
  letI : Arithmetic Nat := mod101Scalar
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  letI : Arithmetic (CubicV a) := cubicVOps a w
  let b := cubicQVector a
  let n := cubicQInverse a w
  let e := res101Read a
  let qi : AAFactorE a := res101ReadVal a n
  let q := normalPolynomial e b n
  let M := MonicQuotient.Q q
  let W := MonicQuotient.root q
  let φ := algebraMap (AAFactorE a) M
  letI : Arithmetic M := ringArith M
  have ne : e.f (n*b (Fin.last 3))=1 := res101One_sound a _ ok.1
  let f : ProgramMap (CubicV a) M :=
    normalizedRead e b n (res101Zero a) (res101Zeros_sound a) ne
  let g : ProgramMap (Spectral101V a) M := embedProgram e φ
  have eq_read (p : CubicV a) : f.f p=ure g.f W p.val := rfl
  have fr (v : Spectral101V a) : f.f (TowerVector.gConst v)=φ (e.f v) := by
    rw [eq_read]
    change ure g.f W [v]=φ (e.f v)
    calc
      _ = g.f v := by simp [ure]
      _ = _ := rfl
  have fW : f.f (TowerVector.gRoot 1)=W := by
    rw [eq_read]
    change ure g.f W [numR 0,numR 1]=W
    simp [ure,g.num]
  have h0 : g.f (numR 0)=0 := by simp only [g.num,native_num,Nat.cast_zero]
  let rowRead : List Nat→M := fun cs=>φ (ure (fun c:Nat=>(c:AAFactorE a)) (aaFactorS a) cs)
  have row (v : Spectral101V a) : rowRead (fill v)=g.f v := by
    have h : ((numR 0:Nat):AAFactorE a)=0 := by
      change ((0:Nat):AAFactorE a)=0
      exact Nat.cast_zero
    change φ (ure (fun c:Nat=>(c:AAFactorE a)) (aaFactorS a) (fill v))=φ (e.f v)
    rw [read_fill _ h]
    rfl
  have spanRead (p : CubicV a) : ure rowRead W (cubicVPad a p)=f.f p := by
    change ure rowRead W ((fill p).map fill)=_
    rw [ure_map_comp]
    have funeq : (fun q=>rowRead (fill q))=g.f := funext row
    change ure (fun q=>rowRead (fill q)) W (fill p)=_
    rw [funeq,read_fill _ h0,eq_read]
  have pr := congrArg (ure rowRead W) (beq_iff_eq.mp ok.2)
  change ure rowRead W (cubicVPad a (cubicNormValue a w*cubicWInvVec a w))=
    ure rowRead W (cubicVPad a (numR 1:CubicV a)) at pr
  rw [spanRead,spanRead,f.mul,f.num] at pr
  have exactK : f.f (cubicNormValue a w)=aaCubicNormUnit (φ (aaFactorActualZ a)) (φ (aaFactorS a)) W := by
    unfold cubicNormValue
    rw [jointNormTape_read f,fr,fr,fW]
    change aaCubicNormUnit (φ (aaFactorActualZ a)) (φ (res101ReadVal a (res101S a))) W=_
    rw [res101Read_root]
  rw [exactK] at pr
  have cert : IsUnit (aaCubicNormUnit (φ (aaFactorActualZ a)) (φ (aaFactorS a)) W) :=
    isUnit_iff_exists_inv.mpr ⟨f.f (cubicWInvVec a w),by simpa using pr⟩
  refine ⟨qi,cubicQLead_sound a w ok.1,?_⟩
  have qeq : q=finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) qi := by
    have funs : (fun i : Fin 4=>e.f (b i))=aaQColumn (aaFactorActualZ a) (aaFactorS a) :=
      funext (cubicQVector_read a)
    change finiteMonic (fun i : Fin 4=>e.f (b i)) qi=_
    rw [funs]
  let Tgt (p : (AAFactorE a)[X]) : Prop :=
    IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) (MonicQuotient.Q p) (aaFactorActualZ a))
      (algebraMap (AAFactorE a) (MonicQuotient.Q p) (aaFactorS a)) (MonicQuotient.root p))
  change Tgt (finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) qi)
  rw [←qeq]
  exact cert

/-- Same physical cubic as the local receipt model when a whole-F Q
leader inverse has been provided. Its specialization is uniquely the
checked inverse, so the verifier never changes the residue branch. -/
theorem cubicKUnit_for_local {a : Spectral101Entry} {fInv : AAFactorE a}
    (fZero : (aaFactorZPoly a fInv).eval (aaFactorActualZ a)=0)
    (qInv : AAFactorZ a fInv) (lf : qInv*aaFactorQ fInv (Fin.last 3)=1)
    (w : CubicResidueWitness) (ok : cubicWitnessPassed a w=true) :
    let q := aaSpecializedCubic fZero qInv
    let M := MonicQuotient.Q q
    IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) M (aaFactorActualZ a))
      (algebraMap (AAFactorE a) M (aaFactorS a)) (MonicQuotient.root q)) := by
  let e := aaFactorZSpecialize fZero
  let d := aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)
  have ec : e qInv*d=1 := by
    have p := congrArg e lf
    rw [map_mul,map_one] at p
    change e qInv * e (aaQColumn (aaFactorZZ fInv) (aaFactorZS fInv) (Fin.last 3))=1 at p
    rw [aaQColumn_map] at p
    change e qInv * aaQColumn ((aaFactorZSpecialize fZero) (aaFactorZZ fInv))
      ((aaFactorZSpecialize fZero) (aaFactorZS fInv)) (Fin.last 3)=1 at p
    rw [aaFactorZSpecialize_root,aaFactorZSpecialize_alg] at p
    exact p
  obtain ⟨i,it,iu⟩ := cubicKUnit_sound a w ok
  have u : i=e qInv := by
    calc
      _ = i*1 := (mul_one i).symm
      _ = i*(e qInv*d) := congrArg (i*·) ec.symm
      _ = e qInv*(i*d) := mul_left_comm _ _ _
      _ = _ := by rw [show i*d=1 from it,mul_one]
  rw [u] at iu
  exact iu

#print axioms cubicQLead_sound
#print axioms cubicKUnit_sound
#print axioms cubicKUnit_for_local

end
end RKResearch.Certified.MixedResidue.AAFour
end
