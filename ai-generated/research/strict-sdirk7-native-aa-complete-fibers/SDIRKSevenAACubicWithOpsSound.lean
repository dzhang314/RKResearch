module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenFastResidueSound
public import SDIRKSevenAACubicResidueSound

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open TowerVector (ure ure_cons fill read_fill embedProgram normalPolynomial normalizedRead)

noncomputable section
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

/-- The check is independent of the chosen correct base multiplication
and interpreted in the exact same specialized physical cubic. -/
theorem cubicFast_sound (a : Spectral101Entry) (iv : List Nat)
    (w : CubicResidueWitness) (ok : cubicFastPassed a iv w=true) :
    ∃ qInv : AAFactorE a,
      qInv*aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)=1 ∧
      let q := finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) qInv
      let M := MonicQuotient.Q q
      IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) M (aaFactorActualZ a))
        (algebraMap (AAFactorE a) M (aaFactorS a)) (MonicQuotient.root q)) := by
  letI : Arithmetic Nat := mod101Scalar
  letI : Arithmetic (Spectral101V a) := fastRes101Ops a iv
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  let e := fastRes101Read a iv
  have same (x : Spectral101V a) : e.f x=res101ReadVal a x := rfl
  let b := fun i : Fin 4=>bihorner (res101Z a) (res101S a) (qCoeffs i)
  let n := cubicQInverse a w
  letI : Arithmetic (CubicV a) := TowerVector.gOps (res101Zero a) (TowerVector.normalizedVec b n)
  let G := jointNormTapeBanks (TowerVector.gConst (res101Z a)) (TowerVector.gConst (res101S a))
    (TowerVector.gRoot 1)
  change (res101EqualOne a (n*b (Fin.last 3)) &&
    (cubicVPad a (G*cubicWInvVec a w)==cubicVPad a (numR 1)))=true at ok
  simp only [Bool.and_eq_true] at ok
  have eta (i : Fin 4) : e.f (b i)=aaQColumn (aaFactorActualZ a) (aaFactorS a) i := by
    change e.f (bihorner (res101Z a) (res101S a) (qCoeffs i))=_
    rw [ProgramMap.bihorner_map e,same (res101Z a),same (res101S a),res101Read_root,←ure_bihorner]
    rfl
  let qi : AAFactorE a := res101ReadVal a n
  let q := normalPolynomial e b n
  let M := MonicQuotient.Q q
  let W := MonicQuotient.root q
  let φ := algebraMap (AAFactorE a) M
  letI : Arithmetic M := ringArith M
  have ne : e.f (n*b (Fin.last 3))=1 := (same _).trans (res101One_sound a _ ok.1)
  let f : ProgramMap (CubicV a) M :=
    normalizedRead e b n (res101Zero a) (fun v t=>(same _).trans (res101Zeros_sound a _ t)) ne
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
    rw [read_fill _ h,same]
    rfl
  have spanRead (p : CubicV a) : ure rowRead W (cubicVPad a p)=f.f p := by
    change ure rowRead W ((fill p).map fill)=_
    rw [ure_map_comp]
    have funeq : (fun q=>rowRead (fill q))=g.f := funext row
    change ure (fun q=>rowRead (fill q)) W (fill p)=_
    rw [funeq,read_fill _ h0,eq_read]
  have pr := congrArg (ure rowRead W) (beq_iff_eq.mp ok.2)
  change ure rowRead W (cubicVPad a (G*cubicWInvVec a w))=
    ure rowRead W (cubicVPad a (numR 1:CubicV a)) at pr
  rw [spanRead,spanRead,f.mul,f.num] at pr
  have exactK : f.f G=aaCubicNormUnit (φ (aaFactorActualZ a)) (φ (aaFactorS a)) W := by
    unfold G
    rw [jointNormTapeBanks_eq,jointNormTape_read f,fr,fr,fW,same (res101Z a),same (res101S a),res101Read_root]
  rw [exactK] at pr
  have cert : IsUnit (aaCubicNormUnit (φ (aaFactorActualZ a)) (φ (aaFactorS a)) W) :=
    isUnit_iff_exists_inv.mpr ⟨f.f (cubicWInvVec a w),by simpa using pr⟩
  have ql : qi*aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)=1 := by
    have z := ne
    rw [e.mul,same n,eta] at z
    exact z
  refine ⟨qi,ql,?_⟩
  have qeq : q=finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) qi := by
    have funs : (fun i : Fin 4=>e.f (b i))=aaQColumn (aaFactorActualZ a) (aaFactorS a) :=
      funext eta
    change finiteMonic (fun i : Fin 4=>e.f (b i)) (e.f n)=_
    rw [funs,same n]
  let Tgt (p : (AAFactorE a)[X]) : Prop :=
    IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) (MonicQuotient.Q p) (aaFactorActualZ a))
      (algebraMap (AAFactorE a) (MonicQuotient.Q p) (aaFactorS a)) (MonicQuotient.root p))
  change Tgt (finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) qi)
  rw [←qeq]
  exact cert


#print axioms cubicFast_sound

end
end RKResearch.Certified.MixedResidue.AAFour
end
