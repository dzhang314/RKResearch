module

public import RKCert.ReviewedNative.SDIRK8LegendreCofactorPencil

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Pencil
open SmallProjectiveCubicCut SmallProjectiveCubicCut.Segre

variable {R : Type*} [CommRing R]

/-- The two middle complementary minors carry the *same* physical scale.
This is an identity before rank is imposed or any minor is inverted. -/
theorem middle_scale (f r : R) (a b c : Bi R) :
    minor1 (scale f r a) (scale f r b) (scale f r c)=f*r*f*minor1 a b c ∧
    minor2 (scale f r a) (scale f r b) (scale f r c)=f*r*f*minor2 a b c := by
  constructor
  · simp only [minor1,Segre.det,Segre.get,scale];ring
  · simp only [minor2,Segre.det,Segre.get,scale];ring

theorem middle_relation_scaled (f r B lam : R) (A pF dF pR dR : Fin 3→R)
    (front : ∀i,pF i=f*A i+B*dF i) (rear : ∀i,pR i=lam*r*A i+lam^2*B*dR i) :
    let q:=row pF dF pR dR
    f*r*f*minor2 (q 0) (q 1) (q 2)=f*r*f*(B*minor1 (q 0) (q 1) (q 2)) := by
  let q:=row pF dF pR dR
  let t:=fun i=>scale f r (q i)
  have ev (i : Fin 3) : (t i).eval ⟨lam,1⟩ ⟨lam*B,1⟩=0 := by
    simp only [t,q,scale,row,Bi.eval,front i,rear i]
    ring
  have m:=affine_minors (t 0) (t 1) (t 2) lam (lam*B) (ev 0) (ev 1) (ev 2)
  have s:=middle_scale f r (q 0) (q 1) (q 2)
  calc
    f*r*f*minor2 (q 0) (q 1) (q 2)=minor2 (t 0) (t 1) (t 2):=s.2.symm
    _=(lam*B)*minor3 (t 0) (t 1) (t 2):=m.2.2
    _=B*minor1 (t 0) (t 1) (t 2):=by rw [m.2.1];ring
    _=f*r*f*(B*minor1 (q 0) (q 1) (q 2)):=by rw [show minor1 (t 0) (t 1) (t 2)=_ from s.1];ring

theorem middle_relation {K : Type*} [Field K] {f r : K} (hf : f≠0) (hr : r≠0)
    (B lam : K) (A pF dF pR dR : Fin 3→K)
    (front : ∀i,pF i=f*A i+B*dF i) (rear : ∀i,pR i=lam*r*A i+lam^2*B*dR i) :
    let q:=row pF dF pR dR
    minor2 (q 0) (q 1) (q 2)=B*minor1 (q 0) (q 1) (q 2) :=
  mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hf hr) hf)
    (middle_relation_scaled f r B lam A pF dF pR dR front rear)

end RKResearch.Certified.Graded.DepthNine.Legendre.Pencil
