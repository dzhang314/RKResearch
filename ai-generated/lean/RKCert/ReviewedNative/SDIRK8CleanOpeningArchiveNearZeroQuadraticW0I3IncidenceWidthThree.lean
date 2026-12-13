module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceCoreRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCoreZHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ2HeadRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceCentreRear
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two additional actual Z powers come from the paid leading
rear relation. Both are introduced in K[X], before mapping
to any time quotient. The sole residual premise is width three. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)
open VerticalHistorical (i38JetMk i38_jet_mk_zero_iff i38_jet_mk_nil)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_I3_core_Z_head_zero (a b : K) (ha : a^2=2) (hb : b^2=3) (k : ℕ) (i : Fin 3) :
    (quadraticW0I3IncidenceCoreRow (k+1) (0:K) (a+b) (quadraticW0Den:K) i).z=0 := by
  let z:=a+b
  let d : K:=quadraticW0Den
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ (k+1) (0:K) z
  let V:=quadraticW0I3IncidencePowerRead (k+1) (0:K) z
  let B:=quadraticI3ExplicitCoreDeck o Q
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let r:=fun j p=>quadraticTapeRead (0:K) z (quadraticTapePrefix (k+1) (quadraticI3TapeDrop j p))
  let h:=quadraticI3GradedRearCubic d V
  have q : Q 2=(6+b)*Q 0 := actual_quadratic_I3_q2_head_relation a b ha hb k
  have rear : h 1+(3+b)*(2*h 2)=0 := actual_quadratic_I3_centre_rear_head_relation a b ha hb k
  have head : Q 0*h 1+(Q 2-3*Q 0)*(2*h 2)=0 := by
    calc
      _=Q 0*(h 1+(3+b)*(2*h 2)) := by rw [q]; ring
      _=0 := by rw [rear,mul_zero]
  change (quadraticI3ExplicitCoreRow 0 d (ordinaryPair B i).z (n i) (Q 0) (Q 2)
    (r 2 quadraticW0I3MiddleLeftCheckedTape) (r 2 quadraticW0I3MiddleLeftMassCheckedTape)
    (r 1 quadraticW0I3RightMassCheckedTape) (r 1 quadraticW0I3RightDefectPremixFinalTape)
    (B (firstMark i)) (B (secondMark i)) (quadraticI3IncidenceForward o) V).z=0
  rw [quadratic_I3_explicit_core_Z_zero_face]
  change 72*(ordinaryPair B i).z^3*(B (firstMark i)).z*(B (secondMark i)).z*
    (r 2 quadraticW0I3MiddleLeftMassCheckedTape*r 1 quadraticW0I3RightMassCheckedTape)*(2*h 2)*
    (Q 0*h 1+(Q 2-3*Q 0)*(2*h 2))=0
  rw [head,mul_zero]

theorem actual_quadratic_I3_core_Z_coeff_zero (a b : K) (ha : a^2=2) (hb : b^2=3) (k : ℕ) (i : Fin 3) :
    ((quadraticW0I3IncidenceCoreRow (k+1) (X:K[X]) (C (a+b)) (C (quadraticW0Den:K)) i).z).coeff 0=0 := by
  let f:=evalRingHom (0:K)
  have r:=quadratic_W0_I3_core_row_map f (k+1) (X:K[X]) (C (a+b)) (C (quadraticW0Den:K)) i
  have e:=congrArg (fun p : Pair K=>p.z) r
  change f (quadraticW0I3IncidenceCoreRow (k+1) (X:K[X]) (C (a+b)) (C (quadraticW0Den:K)) i).z=
    (quadraticW0I3IncidenceCoreRow (k+1) (f X) (f (C (a+b))) (f (C (quadraticW0Den:K))) i).z at e
  rw [coeff_zero_eq_eval_zero]
  simp only [f,coe_evalRingHom,eval_X,eval_C] at e
  exact e.trans (actual_quadratic_I3_core_Z_head_zero a b ha hb k i)

noncomputable def quadraticW0I3IncidencePolynomialRows (a b : K) (i : Fin 3) : Pair K[X] :=
  quadraticW0I3IncidenceCoreRow 16 (X:K[X]) (C (a+b)) (C (quadraticW0Den:K)) i

noncomputable def quadraticW0I3IncidenceFinalCore (a b : K) : K[X] :=
  let row:=quadraticW0I3IncidencePolynomialRows a b
  quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z.divX)
    (quadraticW0I3IncidenceCoreWedge 16 (X:K[X]) (C (a+b)))

private theorem i3_signed_scale_Z {R : Type*} [CommRing R] (t : R) (A Z : Fin 3→R) (W : Fin 3→Fin 3→R) :
    quadraticI3SignedShort A (fun i=>t*Z i) W=t^2*quadraticI3SignedShort A Z W := by
  simp only [quadraticI3SignedShort]
  ring

theorem actual_quadratic_I3_core_extra_two (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticW0I3IncidenceShortCore 16 (X:K[X]) (C (a+b)) (C (quadraticW0Den:K))=
      (X:K[X])^2*quadraticW0I3IncidenceFinalCore a b := by
  let row:=quadraticW0I3IncidencePolynomialRows a b
  let W:=quadraticW0I3IncidenceCoreWedge 16 (X:K[X]) (C (a+b))
  have hz (i : Fin 3) : (row i).z=X*(row i).z.divX := by
    have h : ((row i).z).coeff 0=0 := actual_quadratic_I3_core_Z_coeff_zero a b ha hb 15 i
    have g:=X_mul_divX_add (row i).z
    rw [h,map_zero,add_zero] at g
    exact g.symm
  rw [quadratic_W0_I3_short_core_rows]
  change quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z) W=
    (X:K[X])^2*quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z.divX) W
  rw [funext hz,i3_signed_scale_Z]

theorem actual_quadratic_I3_W0_of_final_core_width_three (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : (X:K[X])^3∣quadraticW0I3IncidenceFinalCore a b) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  let m:=i38JetMk K 4
  let z:=C (a+b)
  let d:=C (quadraticW0Den:K)
  have paid5 : (X:K[X])^5∣quadraticW0I3IncidenceShortCore 16 (X:K[X]) z d := by
    obtain ⟨v,hv⟩:=fit
    refine ⟨v,?_⟩
    change quadraticW0I3IncidenceShortCore 16 (X:K[X]) (C (a+b)) (C (quadraticW0Den:K))=_
    rw [actual_quadratic_I3_core_extra_two a b ha hb,hv,←mul_assoc,←pow_add]
  have em : m (quadraticW0I3IncidenceShortCore 16 (X:K[X]) z d)=0 :=
    (i38_jet_mk_zero_iff (n:=4) _).mpr paid5
  rw [quadratic_W0_I3_short_core_map,quadratic_W0_I3_short_core_clip _ _ _ (i38_jet_mk_nil (K:=K) 4)] at em
  exact actual_quadratic_I3_W0_of_short_core_width_five a b ha hb em

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
