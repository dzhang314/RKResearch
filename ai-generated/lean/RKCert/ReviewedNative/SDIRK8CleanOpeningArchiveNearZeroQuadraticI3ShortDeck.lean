module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleFace
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortFactor
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact polynomial shifts in the supplied-candidate stock
deck. Only the two middle slots are changed. The opening
numerator shifts use the same original q1 zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open VerticalCenter1Sparse (rearScaledDeck rearSlotWeights)
open VerticalCenter2Suffix (ordinaryPair)

variable {K : Type*} [CommRing K]

private theorem i3_X_mul_divX_of_zero (p : K[X]) (h : p.coeff 0=0) :
    (X:K[X])*p.divX=p := by
  have e:=X_mul_divX_add p
  rw [h,map_zero,add_zero] at e
  exact e

theorem quadratic_I3_middle_coeff_zero (u v : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (h2 : (q 2).coeff 0=0) (front : Bool) :
    ((archiveCofactorMiddle (X:K[X]) u v q front).x).coeff 0=0 ∧
    ((archiveCofactorMiddle (X:K[X]) u v q front).z).coeff 0=0 := by
  let f:=evalRingHom (0:K)
  let p:=archiveCofactorMiddle (X:K[X]) u v q front
  have g : f (X:K[X])=0 := by simp [f]
  have r1 : f (q 1)=0 := by simpa only [f,coe_evalRingHom,←coeff_zero_eq_eval_zero] using h1
  have r2 : f (q 2)=0 := by simpa only [f,coe_evalRingHom,←coeff_zero_eq_eval_zero] using h2
  have e : archiveMapPair f p=archiveCofactorMiddle (f X) (f u) (f v) (fun k=>f (q k)) front :=
    cofactor_middle_map f X u v q front
  have m : archiveMapPair f p=(⟨0,0⟩:Pair K) := by
    rw [e,g]
    exact quadratic_I3_zero_face_middle (f u) (f v) (fun k=>f (q k)) r1 r2 front
  have mx:=congrArg (fun a : Pair K=>a.x) m
  have mz:=congrArg (fun a : Pair K=>a.z) m
  change f p.x=0 at mx
  change f p.z=0 at mz
  exact ⟨by simpa only [f,coe_evalRingHom,←coeff_zero_eq_eval_zero,p] using mx,
    by simpa only [f,coe_evalRingHom,←coeff_zero_eq_eval_zero,p] using mz⟩

noncomputable def quadraticI3ShortDeck (u v : K[X]) (q : Fin 4→K[X]) : Fin 6→Pair K[X] :=
  let p:=archiveCofactorDeck (X:K[X]) u v q
  ![p 0,p 1,p 2,⟨(p 3).x.divX,(p 3).z.divX⟩,⟨(p 4).x.divX,(p 4).z.divX⟩,p 5]

noncomputable def quadraticI3ShortOpenings (u : K[X]) (q : Fin 4→K[X]) : Fin 3→K[X] :=
  ![1+u,1+2*u,(q 1).divX]

private theorem i3_rescale_shift_pair (p : Pair K[X]) (hx : p.x.coeff 0=0) (hz : p.z.coeff 0=0) :
    p=(⟨(X:K[X])*p.x.divX,(X:K[X])*p.z.divX⟩:Pair K[X]) := by
  rw [i3_X_mul_divX_of_zero p.x hx,i3_X_mul_divX_of_zero p.z hz] <;> cases p <;> rfl

theorem quadratic_I3_short_deck_eq (u v : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (h2 : (q 2).coeff 0=0) :
    archiveCofactorDeck (X:K[X]) u v q=rearScaledDeck X X (quadraticI3ShortDeck u v q) := by
  have h3:=quadratic_I3_middle_coeff_zero u v q h1 h2 true
  have h4:=quadratic_I3_middle_coeff_zero u v q h1 h2 false
  funext j
  fin_cases j
  · simp [quadraticI3ShortDeck,rearScaledDeck,rearSlotWeights,archiveScalePair]
  · simp [quadraticI3ShortDeck,rearScaledDeck,rearSlotWeights,archiveScalePair]
  · simp [quadraticI3ShortDeck,rearScaledDeck,rearSlotWeights,archiveScalePair]
  · exact i3_rescale_shift_pair _ h3.1 h3.2
  · exact i3_rescale_shift_pair _ h4.1 h4.2
  · simp [quadraticI3ShortDeck,rearScaledDeck,rearSlotWeights,archiveScalePair]

theorem quadratic_I3_short_openings_eq (u v : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (i : Fin 3) :
    (ordinaryPair (quadraticI3ShortDeck u v q) i).x=(X:K[X])*quadraticI3ShortOpenings u q i := by
  fin_cases i
  · rfl
  · rfl
  · exact (i3_X_mul_divX_of_zero (q 1) h1).symm

noncomputable def quadraticI3ShortPolynomial (u v : K[X]) (q : Fin 4→K[X]) : K[X] :=
  quadraticI3Short X v (archiveCleanForwardNumerator u) (quadraticI3ShortDeck u v q)
    (quadraticI3ShortOpenings u q)

theorem quadratic_I3_short_polynomial_factor (u v : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (h2 : (q 2).coeff 0=0) :
    archivePrimitiveI3 (X:K[X]) u v q=
      (X:K[X])^14*(q 0*(archiveBeta v)^2*(2+4*u)^2*quadraticI3ShortPolynomial u v q) := by
  let p:=quadraticI3ShortDeck u v q
  let n:=quadraticI3ShortOpenings u q
  have z : (ordinaryPair p 0).z*(ordinaryPair p 1).z*(ordinaryPair p 2).z=q 0 := by
    change 1*1*q 0=q 0
    simp only [one_mul]
  have e:=quadratic_I3_short_factor (X:K[X]) u v q p n
    (quadratic_I3_short_deck_eq u v q h1 h2) (quadratic_I3_short_openings_eq u v q h1)
  rw [z] at e
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
