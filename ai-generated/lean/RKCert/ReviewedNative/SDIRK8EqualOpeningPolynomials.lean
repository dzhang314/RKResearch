module

public import RKCert.ReviewedNative.SDIRK8FrontSectionOriginalNormGate
public import RKCert.ReviewedNative.NativePencilProjectionLift
public import RKCert.ReviewedNative.GradedPaddedProjection

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial KroneckerSource SymmetricSource

noncomputable def normPoly {R : Type*} [CommRing R] (g : R) : R[X] :=
  Legendre.FullFourth.norm (C g) X X

theorem normPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R→+*S) (g : R) :
    (normPoly g).map φ=normPoly (φ g) := by
  simp only [normPoly,←Polynomial.coe_mapRingHom φ,map_norm]
  simp only [Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X]

theorem clockPoly_eval {R : Type*} [CommRing R] (g u : R) :
    (clockPoly g).eval u=tensorValue g (u+u) (u*u) coefficients := by
  let e := Polynomial.evalRingHom u
  have ex : e (X:R[X])=u := Polynomial.eval_X
  have ec : e (C g)=g := Polynomial.eval_C
  have ea : e ((X:R[X])+X)=u+u := by rw [map_add,ex]
  have em : e ((X:R[X])*X)=u*u := by rw [map_mul,ex]
  change e (clockPoly g)=_
  have h := map_tensor e (C g) ((X:R[X])+X) ((X:R[X])*X) coefficients
  change e (clockPoly g)=tensorValue (e (C g)) (e ((X:R[X])+X)) (e ((X:R[X])*X)) coefficients at h
  rw [ec,ea,em] at h
  exact h

theorem normPoly_eval {R : Type*} [CommRing R] (g u : R) :
    (normPoly g).eval u=Legendre.FullFourth.norm g u u := by
  simpa only [normPoly,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X] using
    map_norm (Polynomial.evalRingHom u) (C g) X X

/-- Eliminate only the shared opening. The size of the two polynomial rows is
fixed before specialization; neither row needs to preserve its degree at a
physical diagonal. -/
noncomputable def equalOpeningProjection : ℤ[X] :=
  (clockPoly (X:ℤ[X])).resultant (normPoly (X:ℤ[X])) 36 (normPoly (X:ℤ[X])).natDegree

theorem projection_zero_of_joint {K : Type*} [Field K] (g u : K)
    (s : tensorValue g (u+u) (u*u) coefficients=0)
    (n : Legendre.FullFourth.norm g u u=0) :
    NativePencilProjection.zEval g equalOpeningProjection=0 := by
  let φ:=NativePencilProjection.zEval g
  have hx : φ (X:ℤ[X])=g := Polynomial.eval₂_X _ _
  exact NativePencilProjection.fixed_resultant_zero_of_common_root φ
    (clockPoly (X:ℤ[X])) (normPoly (X:ℤ[X])) 36 _ (clock_degree _) le_rfl (Or.inl (by decide)) u
    (by rw [←Polynomial.eval_map,clock_map,hx,clockPoly_eval];exact s)
    (by rw [←Polynomial.eval_map,normPoly_map,hx,normPoly_eval];exact n)

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
