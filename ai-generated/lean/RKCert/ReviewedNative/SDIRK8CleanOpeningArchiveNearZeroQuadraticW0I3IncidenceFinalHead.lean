module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalZHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceForwardHead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual constant-time term of the final short I3
vanishes symbolically. Its two positive-time terms still
need exact checks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)

private theorem i3_explicit_A_head {R : Type*} [CommRing R]
    (d m n l Q2 Lx Lz P F : R) (a b : Pair R) (forward : Fin 3→R) (V : Fin 6→R) :
    let h:=quadraticI3GradedRearCubic d V
    let g:=quadraticI3GradedRearQuintic d V
    (quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b forward V).x=
      (24*l*(m*a.z*b.z)*(Lz*P)*(2*h 2)*(g 0-3*g 2))*archiveForwardP forward n m := by
  let h:=quadraticI3GradedRearCubic d V
  let e:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
  have hv:=quadratic_I3_explicit_eo_zero_face 0 m n l Q2 Lx Lz P F a b h
  have hE : e.1.1=72*l*a.z*b.z*Lz*P*(2*h 2) := hv.1
  have hO : e.2.1=24*m*l*a.z*b.z*Lz*P*(2*h 2) := hv.2
  change archiveForwardP forward n m*
      quadraticI3GradedBE d V (0*m) (m-0*n) (e.1.1+0*e.1.2) (e.2.1+0*e.2.2)=_
  simp only [quadraticI3GradedBE,zero_mul,mul_zero,sub_zero,add_zero,zero_add,hE,hO]
  ring

private theorem i3_head_outer {R : Type*} [CommRing R] (a z : R)
    (A Z : Fin 3→R) (W : Fin 3→Fin 3→R) :
    quadraticI3SignedShort (fun i=>a*A i) (fun i=>Z i*z) W=
      (a*z^2)*quadraticI3SignedShort A Z W := by
  simp only [quadraticI3SignedShort]
  ring

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem actual_quadratic_I3_final_A_head_shape (a b : K) :
    ∃ c : K, ∀ i : Fin 3,
      ((quadraticW0I3IncidencePolynomialRows a b i).x).coeff 0=
        c*archiveForwardP (quadraticI3IncidenceForward ((a+b)^3-9*(a+b)))
          (quadraticI3IncidenceOpeningNumerators ((a+b)^3-9*(a+b))
            (quadraticW0I3IncidenceOpeningQ 16 (0:K) (a+b)) i)
          (quadraticW0I3FinalHeadMass a b i) := by
  let f : K[X]→+*K:=constantCoeff
  let z:=a+b
  let d : K:=quadraticW0Den
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (0:K) z
  let V:=quadraticW0I3IncidencePowerRead 16 (0:K) z
  let B:=quadraticI3ExplicitCoreDeck o Q
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let w:=quadraticI3IncidenceForward o
  let m:=quadraticW0I3FinalHeadMass a b
  let h:=quadraticI3GradedRearCubic d V
  let g:=quadraticI3GradedRearQuintic d V
  let read:=fun j P=>quadraticTapeRead (0:K) z (quadraticTapePrefix 16 (quadraticI3TapeDrop j P))
  let Lx:=read 2 quadraticW0I3MiddleLeftCheckedTape
  let Lz:=read 2 quadraticW0I3MiddleLeftMassCheckedTape
  let P:=read 1 quadraticW0I3RightMassCheckedTape
  let F:=read 1 quadraticW0I3RightDefectPremixFinalTape
  have fx : f (X:K[X])=0 := by simp [f]
  have fz : f (C (a+b))=z := by simp [f,z]
  have fd : f (C (quadraticW0Den:K))=d := by simp [f,d]
  have mass0 (i : Fin 3) : (ordinaryPair B i).z=m i := by fin_cases i <;> rfl
  have mass3 (i : Fin 3) : (ordinaryPair B i).z*(B (firstMark i)).z*(B (secondMark i)).z=2*Q 0 := by
    fin_cases i
    · change 2*1*Q 0=_
      ring
    · change 1*2*Q 0=_
      ring
    · change Q 0*2*1=_
      ring
  refine ⟨24*Q 0*(2*Q 0)*(Lz*P)*(2*h 2)*(g 0-3*g 2),?_⟩
  intro i
  have e:=congrArg (fun r : Pair K=>r.x)
    (quadratic_W0_I3_core_row_map f 16 (X:K[X]) (C (a+b)) (C (quadraticW0Den:K)) i)
  change f ((quadraticW0I3IncidencePolynomialRows a b i).x)=
    (quadraticW0I3IncidenceCoreRow 16 (f X) (f (C (a+b))) (f (C (quadraticW0Den:K))) i).x at e
  rw [fx,fz,fd] at e
  change f ((quadraticW0I3IncidencePolynomialRows a b i).x)=_*archiveForwardP w (n i) (m i)
  rw [e]
  change (quadraticI3ExplicitCoreRow 0 d (ordinaryPair B i).z (n i) (Q 0) (Q 2)
      Lx Lz P F (B (firstMark i)) (B (secondMark i)) w V).x=_
  rw [i3_explicit_A_head,mass3,mass0]

omit [CharZero K] in
theorem actual_quadratic_I3_final_wedge_head (a b : K) (i j : Fin 3) :
    let o:=(a+b)^3-9*(a+b)
    let Q:=quadraticW0I3IncidenceOpeningQ 16 (0:K) (a+b)
    let n:=quadraticI3IncidenceOpeningNumerators o Q
    let m:=quadraticW0I3FinalHeadMass a b
    (quadraticW0I3IncidenceCoreWedge 16 (X:K[X]) (C (a+b)) i j).coeff 0=n i*m j-m i*n j := by
  let f : K[X]→+*K:=constantCoeff
  let z:=a+b
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (0:K) z
  let p:=quadraticI3IncidenceOpeningDeck (0:K) o Q
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let m:=quadraticW0I3FinalHeadMass a b
  have fx : f (X:K[X])=0 := by simp [f]
  have fz : f (C (a+b))=z := by simp [f,z]
  have e := quadratic_W0_I3_core_wedge_map f 16 (X:K[X]) (C (a+b)) i j
  rw [fx,fz] at e
  have hm (i : Fin 3) : (ordinaryPair p i).z=m i := by fin_cases i <;> rfl
  change f (quadraticW0I3IncidenceCoreWedge 16 X (C (a+b)) i j)=n i*m j-m i*n j
  rw [e]
  change n i*(ordinaryPair p j).z-(ordinaryPair p i).z*n j=_
  rw [hm i,hm j]

theorem actual_quadratic_I3_final_core_head_zero (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (quadraticW0I3IncidenceFinalCore a b).coeff 0=0 := by
  let f : K[X]→+*K:=constantCoeff
  let o:=(a+b)^3-9*(a+b)
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (0:K) (a+b)
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let m:=quadraticW0I3FinalHeadMass a b
  let A:=fun i=>archiveForwardP (quadraticI3IncidenceForward o) (n i) (m i)
  let Z:=fun i=>(m i)^2
  let W:=fun i j=>n i*m j-m i*n j
  obtain ⟨c,Ac⟩:=actual_quadratic_I3_final_A_head_shape a b
  obtain ⟨e,Zc⟩:=actual_quadratic_I3_final_Z_head_shape a b ha hb
  have aa (i : Fin 3) : f (quadraticW0I3IncidencePolynomialRows a b i).x=c*A i := Ac i
  have zz (i : Fin 3) : f (quadraticW0I3IncidencePolynomialRows a b i).z.divX=Z i*e := Zc i
  have ww (i j : Fin 3) : f (quadraticW0I3IncidenceCoreWedge 16 X (C (a+b)) i j)=W i j :=
    actual_quadratic_I3_final_wedge_head a b i j
  rw [map_add] at ww
  have zero : quadraticI3SignedShort A Z W=0 :=
    actual_quadratic_I3_forward_head_signed_zero a b ha hb 15
  change f (quadraticW0I3IncidenceFinalCore a b)=0
  calc
    _=quadraticI3SignedShort (fun i=>c*A i) (fun i=>Z i*e) W := by
      simp only [quadraticW0I3IncidenceFinalCore,quadraticI3SignedShort,map_mul,map_add,map_sub,aa,zz,ww]
    _=(c*e^2)*quadraticI3SignedShort A Z W := i3_head_outer c e A Z W
    _=0 := by rw [zero,mul_zero]

theorem actual_quadratic_I3_W0_of_final_upper_two (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : (X:K[X])^2∣(quadraticW0I3IncidenceFinalCore a b).divX) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  apply actual_quadratic_I3_W0_of_final_core_width_three a b ha hb
  let p:=quadraticW0I3IncidenceFinalCore a b
  have h : p.coeff 0=0 := actual_quadratic_I3_final_core_head_zero a b ha hb
  have e:=X_mul_divX_add p
  rw [h,map_zero,add_zero] at e
  obtain ⟨q,hq⟩:=fit
  refine ⟨q,?_⟩
  change p=_
  change p.divX=X^2*q at hq
  rw [←e,hq,←mul_assoc,←pow_succ']

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
