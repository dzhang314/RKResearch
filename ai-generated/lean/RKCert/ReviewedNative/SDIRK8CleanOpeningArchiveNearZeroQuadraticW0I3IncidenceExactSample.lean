module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceDeeperZHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalHead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalHead

@[expose] public section

/-! Exact original W=0 sample. The last head is killed by the
already checked forward rank identity with the new deeper Z
head shape. No supposition about the two signed samples enters. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_I3_deeper_core_head_zero (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (quadraticW0I3IncidenceDeeperCore a b).coeff 0=0 := by
  let f : K[X]→+*K:=constantCoeff
  let o:=(a+b)^3-9*(a+b)
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (0:K) (a+b)
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let m:=quadraticW0I3FinalHeadMass a b
  let A:=fun i=>archiveForwardP (quadraticI3IncidenceForward o) (n i) (m i)
  let Z:=fun i=>(m i)^2
  let W:=fun i j=>n i*m j-m i*n j
  obtain ⟨c,Ac⟩:=actual_quadratic_I3_final_A_head_shape a b
  obtain ⟨e,Zc⟩:=actual_quadratic_I3_deeper_Z_head_shape a b ha hb
  have aa (i : Fin 3) : f (quadraticW0I3IncidencePolynomialRows a b i).x=c*A i := Ac i
  have zz (i : Fin 3) : f (quadraticW0I3IncidencePolynomialRows a b i).z.divX.divX=Z i*e := Zc i
  have ww (i j : Fin 3) : f (quadraticW0I3IncidenceCoreWedge 16 X (C (a+b)) i j)=W i j :=
    actual_quadratic_I3_final_wedge_head a b i j
  rw [map_add] at ww
  have zero : quadraticI3SignedShort A Z W=0 :=
    actual_quadratic_I3_forward_head_signed_zero a b ha hb 15
  change f (quadraticW0I3IncidenceDeeperCore a b)=0
  calc
    _=quadraticI3SignedShort (fun i=>c*A i) (fun i=>Z i*e) W := by
      simp only [quadraticW0I3IncidenceDeeperCore,quadraticI3SignedShort,map_mul,map_add,map_sub,aa,zz,ww]
    _=(c*e^2)*quadraticI3SignedShort A Z W := i3_head_outer c e A Z W
    _=0 := by rw [zero,mul_zero]

theorem actual_quadratic_I3_final_core_dvd_three (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (X:K[X])^3∣quadraticW0I3IncidenceFinalCore a b := by
  obtain ⟨p,hp⟩:=X_dvd_iff.mpr (actual_quadratic_I3_deeper_core_head_zero a b ha hb)
  refine ⟨p,?_⟩
  rw [actual_quadratic_I3_final_factor_two a b ha hb,hp,←mul_assoc,←pow_succ]

theorem actual_quadratic_I3_W0_exact_sample (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) :=
  actual_quadratic_I3_W0_of_final_core_width_three a b ha hb
    (actual_quadratic_I3_final_core_dvd_three a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
