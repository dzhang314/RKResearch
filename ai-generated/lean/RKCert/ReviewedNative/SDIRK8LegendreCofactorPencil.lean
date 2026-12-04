module

public import RKCert.ReviewedNative.ThreeBilinearSegre

@[expose] public section

/-! Three interpolated coefficient equations, with possibly singular coefficient
matrix. The integer row scales are kept before cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Pencil
open SmallProjectiveCubicCut SmallProjectiveCubicCut.Segre

variable {R : Type*} [CommRing R]

def row (pF dF pR dR : Fin 3→R) (i : Fin 3) : Bi R :=
  ⟨pR i,-pF i,dF i,-dR i⟩

def scale (f r : R) (p : Bi R) : Bi R :=
  ⟨f*p.zz,r*p.xz,r*p.zx,f*p.xx⟩

def raw (f r : R) (a b c : Bi R) : R :=
  r^2*minor0 a b c*minor3 a b c-f^2*minor1 a b c*minor2 a b c

theorem scaled_gate (f r : R) (a b c : Bi R) :
    gate (scale f r a) (scale f r b) (scale f r c)=(f*r)^2*raw f r a b c := by
  have zero : minor0 (scale f r a) (scale f r b) (scale f r c)=r*r*f*minor0 a b c := by
    simp only [minor0,Segre.det,Segre.get,scale]
    ring
  have one : minor1 (scale f r a) (scale f r b) (scale f r c)=f*r*f*minor1 a b c := by
    simp only [minor1,Segre.det,Segre.get,scale]
    ring
  have two : minor2 (scale f r a) (scale f r b) (scale f r c)=f*r*f*minor2 a b c := by
    simp only [minor2,Segre.det,Segre.get,scale]
    ring
  have three : minor3 (scale f r a) (scale f r b) (scale f r c)=f*r*r*minor3 a b c := by
    simp only [minor3,Segre.det,Segre.get,scale]
    ring
  rw [gate,zero,one,two,three,raw]
  ring

/-- Division-free: neither the two scales, the pencil parameter, the defect
multiplier, nor a single minor is assumed nonzero. -/
theorem raw_times_scales_zero (f r B lam : R) (A pF dF pR dR : Fin 3→R)
    (front : ∀i,pF i=f*A i+B*dF i) (rear : ∀i,pR i=lam*r*A i+lam^2*B*dR i) :
    (f*r)^2*raw f r (row pF dF pR dR 0) (row pF dF pR dR 1) (row pF dF pR dR 2)=0 := by
  have eval (i : Fin 3) : (scale f r (row pF dF pR dR i)).eval ⟨lam,1⟩ ⟨lam*B,1⟩=0 := by
    simp only [scale,row,Bi.eval,front i,rear i]
    ring
  rw [←scaled_gate]
  exact gate_zero _ _ _ lam (lam*B) (eval 0) (eval 1) (eval 2)

theorem raw_zero {K : Type*} [Field K] {f r : K} (hf : f≠0) (hr : r≠0)
    (B lam : K) (A pF dF pR dR : Fin 3→K)
    (front : ∀i,pF i=f*A i+B*dF i) (rear : ∀i,pR i=lam*r*A i+lam^2*B*dR i) :
    raw f r (row pF dF pR dR 0) (row pF dF pR dR 1) (row pF dF pR dR 2)=0 :=
  (mul_eq_zero.mp (raw_times_scales_zero f r B lam A pF dF pR dR front rear)).resolve_left
    (pow_ne_zero _ (mul_ne_zero hf hr))

end RKResearch.Certified.Graded.DepthNine.Legendre.Pencil
