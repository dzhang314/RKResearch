module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3PerturbedPrimitive
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceExactSample
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3SampleFit
import RKCert.ReviewedNative.ValuationMonicTimeJetModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual original I3 changes only in order at least 47
when the literal W=0 ordinate changes in order at least 19.
The two signed samples therefore use the single paid W=0 proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard)
open VerticalCenter2Suffix (ordinaryPair)
open VerticalHistorical (i38JetMk I38JetQuotient i38_jet_mk_eq_iff)

private theorem i3_perturb_short_map {R U : Type*} [CommRing R] [CommRing U]
    (f : R→+*U) (g v : R) (a n : Fin 3→R) (p : Fin 6→Pair R) :
    f (quadraticI3Short g v a p n)=quadraticI3Short (f g) (f v)
      (fun i=>f (a i)) (fun i=>archiveMapPair f (p i)) (fun i=>f (n i)) := by
  simp [quadraticI3Short,quadraticI3ShortA,quadraticI3ShortB,quadraticI3ShortZ,quadraticI3ShortWedge,
    archiveDividedBE,archiveDividedZE,archiveRearD,archiveRearT,archiveRearPWithoutBeta,
    archiveSignedCoefficients,archiveBeta,archiveFeed,archiveForwardP,ordinaryPair,archiveMapPair,
    archive_divided_E_map,archive_nodalO_map,map_ofNat]

private theorem i3_perturb_pair_ext {R : Type*} (p q : Pair R)
    (hx : p.x=q.x) (hz : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

variable {K : Type*} [Field K]

private noncomputable def i3_perturb_trim_deck (p : Fin 6→Pair K[X]) : Fin 6→Pair K[X] :=
  ![p 0,p 1,p 2,⟨(p 3).x.divX,(p 3).z.divX⟩,⟨(p 4).x.divX,(p 4).z.divX⟩,p 5]

private theorem i3_perturb_trim_deck_congr {R : Type*} [CommRing R] (m : K[X]→+*R)
    (p₀ p₁ : Fin 6→Pair K[X])
    (full : ∀ i,archiveMapPair m (p₁ i)=archiveMapPair m (p₀ i))
    (tx : ∀ i,m (p₁ i).x.divX=m (p₀ i).x.divX)
    (tz : ∀ i,m (p₁ i).z.divX=m (p₀ i).z.divX)
    (i : Fin 6) :
    archiveMapPair m (i3_perturb_trim_deck p₁ i)=archiveMapPair m (i3_perturb_trim_deck p₀ i) := by
  fin_cases i
  · exact full 0
  · exact full 1
  · exact full 2
  · exact i3_perturb_pair_ext _ _ (tx 3) (tz 3)
  · exact i3_perturb_pair_ext _ _ (tx 4) (tz 4)
  · exact full 5

private theorem i3_perturb_openings_congr {R : Type*} [CommRing R] (m : K[X]→+*R)
    (u : K[X]) (q₀ q₁ : Fin 4→K[X])
    (at2 : m (q₁ 1).divX=m (q₀ 1).divX) (i : Fin 3) :
    m (quadraticI3ShortOpenings u q₁ i)=m (quadraticI3ShortOpenings u q₀ i) := by
  fin_cases i
  · rfl
  · rfl
  · exact at2

private theorem i3_perturb_short_observation
    (u v₀ v₁ : K[X]) (q₀ q₁ : Fin 4→K[X])
    (near : (X:K[X])^19∣v₁-v₀) (qNear : ∀ i,(X:K[X])^18∣q₁ i-q₀ i) :
    i38JetMk K 16 (quadraticI3ShortPolynomial u v₁ q₁)=
      i38JetMk K 16 (quadraticI3ShortPolynomial u v₀ q₀) := by
  let f:=i38JetMk K 17
  let m:=i38JetMk K 16
  let p₀:=archiveCofactorDeck (X:K[X]) u v₀ q₀
  let p₁:=archiveCofactorDeck (X:K[X]) u v₁ q₁
  let s₀:=quadraticI3ShortDeck u v₀ q₀
  let s₁:=quadraticI3ShortDeck u v₁ q₁
  let n₀:=quadraticI3ShortOpenings u q₀
  let n₁:=quadraticI3ShortOpenings u q₁
  let a:=archiveCleanForwardNumerator u
  have fv : f v₁=f v₀ :=
    (i38_jet_mk_eq_iff (n:=17) _ _).mpr (dvd_trans (pow_dvd_pow X (by decide)) near)
  have fq (i : Fin 4) : f (q₁ i)=f (q₀ i) :=
    (i38_jet_mk_eq_iff (n:=17) _ _).mpr (qNear i)
  have pF (i : Fin 6) : archiveMapPair f (p₁ i)=archiveMapPair f (p₀ i) := by
    change archiveMapPair f (archiveCofactorDeck (X:K[X]) u v₁ q₁ i)=
      archiveMapPair f (archiveCofactorDeck (X:K[X]) u v₀ q₀ i)
    rw [archive_deck_map,archive_deck_map,fv,funext fq]
  have dx (i : Fin 6) : (X:K[X])^18∣(p₁ i).x-(p₀ i).x :=
    (i38_jet_mk_eq_iff (n:=17) _ _).mp (congrArg (fun p : Pair (I38JetQuotient K 17)=>p.x) (pF i))
  have dz (i : Fin 6) : (X:K[X])^18∣(p₁ i).z-(p₀ i).z :=
    (i38_jet_mk_eq_iff (n:=17) _ _).mp (congrArg (fun p : Pair (I38JetQuotient K 17)=>p.z) (pF i))
  have clip {P Q : K[X]} (e : (X:K[X])^18∣P-Q) : m P=m Q :=
    (i38_jet_mk_eq_iff (n:=16) _ _).mpr (dvd_trans (pow_dvd_pow X (by decide)) e)
  have strip {P Q : K[X]} (e : (X:K[X])^18∣P-Q) : m P.divX=m Q.divX :=
    (i38_jet_mk_eq_iff (n:=16) _ _).mpr (quadratic_I3_divX_congr 17 e)
  have pM (i : Fin 6) : archiveMapPair m (p₁ i)=archiveMapPair m (p₀ i) :=
    i3_perturb_pair_ext _ _ (clip (dx i)) (clip (dz i))
  have sM (i : Fin 6) : archiveMapPair m (s₁ i)=archiveMapPair m (s₀ i) := by
    change archiveMapPair m (i3_perturb_trim_deck p₁ i)=
      archiveMapPair m (i3_perturb_trim_deck p₀ i)
    exact i3_perturb_trim_deck_congr m p₀ p₁ pM (fun j=>strip (dx j)) (fun j=>strip (dz j)) i
  have nM (i : Fin 3) : m (n₁ i)=m (n₀ i) :=
    i3_perturb_openings_congr m u q₀ q₁ (strip (qNear 1)) i
  have mv : m v₁=m v₀ := clip (dvd_trans (pow_dvd_pow X (by decide)) near)
  change m (quadraticI3Short X v₁ a s₁ n₁)=m (quadraticI3Short X v₀ a s₀ n₀)
  rw [i3_perturb_short_map,i3_perturb_short_map,mv,funext sM,funext nM]

private theorem i3_perturb_beta_observation {R U : Type*} [CommRing R] [CommRing U]
    (f : R→+*U) (v₀ v₁ : R) (h : f v₁=f v₀) :
    f (archiveBeta v₁)=f (archiveBeta v₀) := by
  simp only [archiveBeta,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,h]

private theorem i3_perturb_jet_product_dvd
    (A₀ A₁ B₀ B₁ c S₀ S₁ : K[X])
    (hA : i38JetMk K 16 A₁=i38JetMk K 16 A₀)
    (hB : i38JetMk K 16 B₁=i38JetMk K 16 B₀)
    (hS : i38JetMk K 16 S₁=i38JetMk K 16 S₀) :
    (X:K[X])^17∣A₁*B₁^2*c^2*S₁-A₀*B₀^2*c^2*S₀ := by
  have hM : i38JetMk K 16 (A₁*B₁^2*c^2*S₁)=i38JetMk K 16 (A₀*B₀^2*c^2*S₀) := by
    simp only [map_mul,map_pow,hA,hB,hS]
  exact (i38_jet_mk_eq_iff (n:=16) (A₁*B₁^2*c^2*S₁) (A₀*B₀^2*c^2*S₀)).mp hM

private theorem i3_perturb_jet_cut {n : ℕ} {P Q : K[X]} (h : (17:ℕ)≤n)
    (e : (X:K[X])^n∣P-Q) :
    i38JetMk K 16 P=i38JetMk K 16 Q :=
  (i38_jet_mk_eq_iff (n:=16) P Q).mpr (dvd_trans (pow_dvd_pow (X:K[X]) h) e)

private theorem i3_perturb_short_product
    (u v₀ v₁ : K[X]) (q₀ q₁ : Fin 4→K[X])
    (near : (X:K[X])^19∣v₁-v₀) (qNear : ∀ i,(X:K[X])^18∣q₁ i-q₀ i) :
    let M:=fun v q=>q 0*(archiveBeta v)^2*(2+4*u)^2*quadraticI3ShortPolynomial u v q
    (X:K[X])^17∣M v₁ q₁-M v₀ q₀ := by
  have hv : i38JetMk K 16 v₁=i38JetMk K 16 v₀ :=
    i3_perturb_jet_cut (show (17:ℕ)≤19 by decide) near
  have hq : i38JetMk K 16 (q₁ 0)=i38JetMk K 16 (q₀ 0) :=
    i3_perturb_jet_cut (show (17:ℕ)≤18 by decide) (qNear 0)
  have hb := i3_perturb_beta_observation (i38JetMk K 16) v₀ v₁ hv
  have hs := i3_perturb_short_observation u v₀ v₁ q₀ q₁ near qNear
  exact i3_perturb_jet_product_dvd (q₀ 0) (q₁ 0) (archiveBeta v₀) (archiveBeta v₁)
    (2+4*u) (quadraticI3ShortPolynomial u v₀ q₀) (quadraticI3ShortPolynomial u v₁ q₁) hq hb hs

private theorem i3_perturb_original_factor (u v : K[X]) (live : rearGuard u*rearGuard v≠0)
    (first : ∀ i : Fin 3,archiveSectionCofactors (X:K[X]) u v i.castSucc=
      X*(archiveSectionCofactors (X:K[X]) u v i.castSucc).divX)
    (z1 : (archiveSectionCofactors (X:K[X]) u v 1).divX.coeff 0=0)
    (z2 : (archiveSectionCofactors (X:K[X]) u v 2).divX.coeff 0=0) :
    let q:=fun i=>(archiveSectionCofactors (X:K[X]) u v i).divX
    (archiveOppositeI3 (X:K[X]) u).eval v=
      (X:K[X])^30*(q 0*(archiveBeta v)^2*(2+4*u)^2*quadraticI3ShortPolynomial u v q) := by
  let p:=archiveSectionCofactors (X:K[X]) u v
  let q:=fun i=>(p i).divX
  have guard : archiveSectionGuard (X:K[X]) u v≠0 := by
    simpa only [archiveSectionGuard,mul_assoc] using
      (mul_ne_zero (pow_ne_zero 4 (X_ne_zero (R:=K))) live)
  rw [archive_I3_eval_at_polynomial u v guard]
  change archivePrimitiveI3 (X:K[X]) u v p=_
  rw [archive_I3_congr_first_three _ _ _ p (fun i=>X*q i) (first 0) (first 1) (first 2),
    archive_I3_primitive_scale_sixteen,quadratic_I3_short_polynomial_factor u v q z1 z2,
    ←mul_assoc,←pow_add]

variable [CharZero K]

theorem actual_quadratic_I3_original_perturbation (a b : K) (ha : a^2=2) (hb : b^2=3)
    (v₁ : K[X]) (near : (X:K[X])^19∣v₁-quadraticJetCentre b (quadraticLiteralJet a b)) :
    let P:=archiveOppositeI3 (X:K[X]) (C (1+a))
    (X:K[X])^47∣P.eval v₁-P.eval (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  let u:=C (1+a)
  let v₀:=quadraticJetCentre b (quadraticLiteralJet a b)
  let P:=archiveOppositeI3 (X:K[X]) u
  let q₀:=fun i=>(archiveSectionCofactors (X:K[X]) u v₀ i).divX
  let q₁:=fun i=>(archiveSectionCofactors (X:K[X]) u v₁ i).divX
  let M:=fun v q=>q 0*(archiveBeta v)^2*(2+4*u)^2*quadraticI3ShortPolynomial u v q
  obtain ⟨g0,g1,ff,z01,z02,z11,z12,qq⟩:=
    actual_quadratic_perturbed_primitive_packet a b ha hb v₁ near
  have e0 : P.eval v₀=(X:K[X])^30*M v₀ q₀ :=
    i3_perturb_original_factor u v₀ g0 (fun i=>(ff i).1) z01 z02
  have e1 : P.eval v₁=(X:K[X])^30*M v₁ q₁ :=
    i3_perturb_original_factor u v₁ g1 (fun i=>(ff i).2) z11 z12
  have d : (X:K[X])^17∣M v₁ q₁-M v₀ q₀ :=
    i3_perturb_short_product u v₀ v₁ q₀ q₁ near qq
  change (X:K[X])^47∣P.eval v₁-P.eval v₀
  rw [e1,e0,←mul_sub,show (47:ℕ)=30+17 by rfl,pow_add]
  exact mul_dvd_mul_left _ d

theorem actual_quadratic_I3_perturbed_exact_sample (a b : K) (ha : a^2=2) (hb : b^2=3)
    (v₁ : K[X]) (near : (X:K[X])^19∣v₁-quadraticJetCentre b (quadraticLiteralJet a b)) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval v₁ := by
  have e:=actual_quadratic_I3_original_perturbation a b ha hb v₁ near
  have d:=dvd_trans (pow_dvd_pow (X:K[X]) (show (46:ℕ)≤47 by decide)) e
  simpa only [sub_add_cancel] using dvd_add d (actual_quadratic_I3_W0_exact_sample a b ha hb)

theorem actual_quadratic_I3_universal_open_tail (a b : K) (ha : a^2=2) (hb : b^2=3) :
    C ((X:K[X])^46)∣(archiveOppositeI3 (X:K[X]) (C (1+a))).comp
      (C (quadraticJetCentre b (quadraticLiteralJet a b))+C ((X:K[X])^19)*X) := by
  apply actual_quadratic_I3_open_tail_of_three_samples a b (quadraticLiteralJet a b)
  · exact actual_quadratic_I3_W0_exact_sample a b ha hb
  · apply actual_quadratic_I3_perturbed_exact_sample a b ha hb
    simpa only [add_sub_cancel_left] using (dvd_rfl : (X:K[X])^19∣(X:K[X])^19)
  · apply actual_quadratic_I3_perturbed_exact_sample a b ha hb
    rw [show quadraticJetCentre b (quadraticLiteralJet a b)-(X:K[X])^19-
      quadraticJetCentre b (quadraticLiteralJet a b)= -(X:K[X])^19 by ring]
    exact dvd_neg.mpr dvd_rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
