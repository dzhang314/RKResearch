module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedI3Sample
import all RKCert.ReviewedNative.MonicCoefficientModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The same three candidate polynomials are read in the 33-slot
normalized residual window and the 30-slot primitive incidence
window. Both model fits remain explicit hypotheses. The maps and
the guard check are exact, and apply to either sign of the radical. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut MonicCoefficientModel
open VerticalHistorical (i38JetMk i38JetMap i38_jet_mk_of_coeff i38_jet_mk_eq_iff i38_jet_mk_zero_iff)
open ArchiveQ0 (cut rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn normalized_map)
open RKResearch.Certified.PolynomialFourColumnGuard

section Map
variable {R S : Type*} [CommRing R] [CommRing S]

def quadraticNormalizedResidual (g u v : R) (i : Fin 3) : R :=
  undo (cut g u) (cut g v)
    (residualCofactors g (rearGuard u) (rearGuard v) (cofactors (normalized g u v))) i.castSucc

private theorem quadratic_det_map (f : R→+*S) (a b c : Segre.Col R) :
    f (Segre.det a b c)=Segre.det (mapColumn f a) (mapColumn f b) (mapColumn f c) := by
  simp only [Segre.det,mapColumn,map_mul,map_add,map_sub]

theorem quadratic_normalized_residual_map (f : R→+*S) (g u v : R) (i : Fin 3) :
    f (quadraticNormalizedResidual g u v i)=quadraticNormalizedResidual (f g) (f u) (f v) i := by
  have dm (j k l : Fin 4) :
      f (Segre.det (normalized g u v j) (normalized g u v k) (normalized g u v l))=
        Segre.det (normalized (f g) (f u) (f v) j)
          (normalized (f g) (f u) (f v) k) (normalized (f g) (f u) (f v) l) := by
    rw [quadratic_det_map,normalized_map,normalized_map,normalized_map]
  have cf (j : Fin 4) : f (cofactors (normalized g u v) j)=cofactors (normalized (f g) (f u) (f v)) j := by
    fin_cases j <;> simp [cofactors,dm]
  fin_cases i <;> simp [quadraticNormalizedResidual,undo,residualCofactors,cut,rearGuard,cf,map_ofNat]

end Map

variable {K : Type*} [Field K] [CharZero K]

def quadraticW0StrippedCoord (i : Fin 4) (j : ℕ) : QuadraticModel :=
  if hi : i.val<3 then
    if hj : j<30 then
      MonicCoefficientModel.ofCoeffs (fun k =>
        let q := quadraticStrippedCentreQ ⟨i.val,hi⟩ ⟨j,hj⟩ k
        (q.1:ℚ)/(q.2:ℚ))
    else 0
  else 0

noncomputable def quadraticW0Stripped (n : ℕ) (i : Fin 4) : QuadraticWindow n :=
  MonicCoefficientModel.ofCoeffs (fun j => quadraticW0StrippedCoord i j.val)

noncomputable def quadraticW0StrippedPolynomial (a b : K) (ha : a^2=2) (hb : b^2=3)
    (i : Fin 4) : K[X] :=
  coefficientPoly (fun j : Fin 30 => quadraticModelRead a b ha hb (quadraticW0StrippedCoord i j.val))

theorem quadratic_model_time_read_W0_stripped (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) (i : Fin 4) :
    i38JetMap (quadraticModelRead a b ha hb) n (quadraticW0Stripped n i)=
      i38JetMk K n (quadraticW0StrippedPolynomial a b ha hb i) := by
  let f:=quadraticModelRead a b ha hb
  let Q:=quadraticW0StrippedPolynomial a b ha hb i
  have read (j : Fin (n+1)) : Q.coeff j.val=f (MonicCoefficientModel.coeff (quadraticW0Stripped n i) j) := by
    rw [quadraticW0Stripped,coeff_ofCoeffs]
    change (coefficientPoly (fun k : Fin 30 => f (quadraticW0StrippedCoord i k.val))).coeff j.val=_
    by_cases hj : j.val<30
    · exact coefficientPoly_coeff _ ⟨j.val,hj⟩
    · have z : quadraticW0StrippedCoord i j.val=0 := by
        unfold quadraticW0StrippedCoord
        split <;> rfl
      rw [z,map_zero]
      exact (degree_lt_iff_coeff_zero _ 30).mp (degree_sum_fin_lt _) _ (Nat.le_of_not_gt hj)
  have r:=i38_jet_mk_of_coeff (RingHom.id K) f Q (quadraticW0Stripped n i)
    (fun j=>by simpa only [RingHom.id_apply] using read j)
  simpa only [Polynomial.map_id,f,Q] using r.symm

theorem actual_quadratic_W0_stripped_guard (a b : K) (ha : a^2=2) (hb : b^2=3) :
    rearGuard (C (1+a))*rearGuard (quadraticJetCentre b (quadraticLiteralJet a b))≠0 := by
  let u : K:=1+a
  let c : K:=(3+b)/2
  have hU : u^2-2*u-1=0 := by unfold u; linear_combination ha
  have hV : 2*c^2-6*c+3=0 := by unfold c; linear_combination (1/2:K)*hb
  have u0 : u≠0 := by intro h; rw [h] at hU; norm_num at hU
  have u1 : u≠1 := by intro h; rw [h] at hU; norm_num at hU
  have u2 : u≠2 := by intro h; rw [h] at hU; norm_num at hU
  have c0 : c≠0 := by intro h; rw [h] at hV; norm_num at hV
  have c1 : c≠1 := by intro h; rw [h] at hV; norm_num at hV
  have c2 : c≠2 := by intro h; rw [h] at hV; norm_num at hV
  have guard (x : K) (h0 : x≠0) (h1 : x≠1) (h2 : x≠2) : rearGuard x≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))) (sub_ne_zero.mpr h2)
  let e:=evalRingHom (0:K)
  have eu : e (C (1+a))=u := eval_C
  have ev : e (quadraticJetCentre b (quadraticLiteralJet a b))=c := by simp [e,quadraticJetCentre,c]
  intro zero
  have m:=congrArg e zero
  simp only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat,map_zero,eu,ev] at m
  exact mul_ne_zero (guard u u0 u1 u2) (guard c c0 c1 c2) m

def QuadraticW0NormalizedFit : Prop :=
  ∀ i : Fin 3,quadraticNormalizedResidual (quadraticModelDiagonal 32) (quadraticModelLeft 32) (quadraticModelW0 32) i=
    (quadraticModelDiagonal 32)^3*quadraticW0Stripped 32 i.castSucc

def QuadraticW0IncidenceFit : Prop :=
  archivePrimitiveI3 (quadraticModelDiagonal 29) (quadraticModelLeft 29) (quadraticModelW0 29) (quadraticW0Stripped 29)=0

/-- Stock incidence at the literal W=0 sample. The two precise
computational identities must be supplied as kernel theorems. -/
theorem actual_quadratic_I3_W0_of_model (a b : K) (ha : a^2=2) (hb : b^2=3)
    (normalizedFit : QuadraticW0NormalizedFit) (incidenceFit : QuadraticW0IncidenceFit) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let F (n : ℕ):=i38JetMap (quadraticModelRead a b ha hb) n
  have hg (n : ℕ) : F n (quadraticModelDiagonal n)=i38JetMk K n (X:K[X]) :=
    quadratic_model_time_read_diagonal a b ha hb n
  have hu (n : ℕ) : F n (quadraticModelLeft n)=i38JetMk K n u :=
    quadratic_model_time_read_left a b ha hb n
  have hv (n : ℕ) : F n (quadraticModelW0 n)=i38JetMk K n v :=
    quadratic_model_time_read_W0 a b ha hb n
  have hq (n : ℕ) (i : Fin 4) : F n (quadraticW0Stripped n i)=i38JetMk K n (q i) :=
    quadratic_model_time_read_W0_stripped a b ha hb n i
  have norm (i : Fin 3) : (X:K[X])^33∣quadraticNormalizedResidual X u v i-X^3*q i.castSucc := by
    have e:=congrArg (F 32) (normalizedFit i)
    rw [quadratic_normalized_residual_map,map_mul,map_pow,hg,hu,hv,hq,←quadratic_normalized_residual_map,←map_pow,←map_mul] at e
    exact (i38_jet_mk_eq_iff _ _).mp e
  have incidence : (X:K[X])^30∣archivePrimitiveI3 X u v q := by
    have e:=congrArg (F 29) incidenceFit
    have qmap : (fun i=>F 29 (quadraticW0Stripped 29 i))=(fun i=>i38JetMk K 29 (q i)) :=
      funext (hq 29)
    rw [archivePrimitiveI3_map,hg,hu,hv,qmap,←archivePrimitiveI3_map,map_zero] at e
    exact (i38_jet_mk_zero_iff _).mp e
  exact actual_quadratic_I3_sample_of_stripped_packet u v q 30
    (actual_quadratic_W0_stripped_guard a b ha hb) norm incidence

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
