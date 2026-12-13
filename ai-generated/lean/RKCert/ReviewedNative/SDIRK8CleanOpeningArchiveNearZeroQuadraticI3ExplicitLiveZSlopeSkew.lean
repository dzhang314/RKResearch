module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCoreZSlope
import Mathlib.Tactic.Ring

@[expose] public section

/-! The live first explicit-time Z slope has only one noncommon
opening part, a polynomial multiple of the original rear defect. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
variable {R : Type*} [CommRing R]

def quadraticI3FlatZSlope (l Q2 Lx Lz P F : R) (h : Fin 3→R) : R :=
  quadraticI3ExplicitZSlope 1 0 l Q2 Lx Lz P F ⟨0,1⟩ ⟨0,1⟩ h

private theorem i3_z_slope_reads (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let p:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
    let B:=Lz*P
    let A:=Lx*P
    let J:= -4*B+A+Lz*F
    let Y:= -4*A+Lx*F
    let D:=a.z*b.z
    let s:=a.x*b.z+a.z*b.x
    let f:=a.x*b.x
    let H:=h 1
    let U:=2*h 2
    p.1.c0=72*l*D*B*U ∧
    p.1.c1=l*D*(288*B*H+144*J*U-336*A*U)-192*l*s*B*U-144*Q2*D*B*U ∧
    3*p.2.c1-m*p.1.c1+n*p.1.c0=72*m*D*B*(2*l*H+(Q2-6*l)*U) ∧
    p.1.c2=l*(D*(672*B*h 0+672*J*H-1344*A*H-336*Y*U)+
        s*(-672*B*H-336*J*U+1008*A*U)+672*f*B*U)+
      Q2*(D*(-672*B*H-336*J*U+672*A*U)+336*s*B*U) ∧
    p.2.c2= -(m*l)*(D*(-672*B*h 0+672*B*H-336*J*H+336*J*U+672*A*H-672*A*U+112*Y*U)+
        s*(336*B*H-336*B*U+112*J*U-336*A*U)-224*f*B*U)+
      (n*l+m*Q2)*(D*(-144*B*H+144*B*U-48*J*U+112*A*U)+64*s*B*U) := by
  let e:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
  let p:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
  have lo : e=((p.1.c0,p.1.c1),(p.2.c0,p.2.c1)) :=
    quadratic_I3_eo_three_low_faces m n l Q2 Lx Lz P F a b h
  have h0:= (quadratic_I3_explicit_eo_zero_face 0 m n l Q2 Lx Lz P F a b h).1
  have h1:= (quadratic_I3_explicit_eo_tail_zero_face m n l Q2 Lx Lz P F a b h).1
  have hd:= quadratic_I3_explicit_delta_zero_face m n l Q2 Lx Lz P F a b h
  change e.1.1=_ at h0
  change e.1.2=_ at h1
  change 3*e.2.2-m*e.1.2+n*e.1.1=_ at hd
  rw [lo] at h0 h1 hd
  have high:=quadratic_I3_eo_three_high_faces m n l Q2 Lx Lz P F a b h
  refine ⟨?_,h1,?_,high.1,high.2⟩
  · change p.1.c0=_
    change p.1.c0=_ at h0
    rw [h0]
    ring
  · change 3*p.2.c1-m*p.1.c1+n*p.1.c0=_
    change 3*p.2.c1-m*p.1.c1+n*p.1.c0=_ at hd
    rw [hd]
    ring

theorem quadratic_I3_explicit_Z_slope_opening_skew (m n l Q2 Lx Lz P F : R)
    (a b : Pair R) (h : Fin 3→R) :
    let D:=a.z*b.z
    let S:=a.x*b.z+a.z*b.x
    let r:=l*h 1+(Q2-3*l)*(2*h 2)
    quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h=
      m^3*D*quadraticI3FlatZSlope l Q2 Lx Lz P F h-
        144*(Lz*P)*(2*h 2)*r*(m^3*S+2*m^2*n*D) := by
  let e:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
  let f:=quadraticI3ExplicitEOThree 1 0 l Q2 Lx Lz P F (⟨0,1⟩:Pair R) ⟨0,1⟩ h
  let D:=a.z*b.z
  let S:=a.x*b.z+a.z*b.x
  let r:=l*h 1+(Q2-3*l)*(2*h 2)
  let k:= -h 1+6*h 2
  obtain ⟨e0,e1,d0,e2,o2⟩:=i3_z_slope_reads m n l Q2 Lx Lz P F a b h
  obtain ⟨f0,f1,c0,f2,p2⟩:=i3_z_slope_reads 1 0 l Q2 Lx Lz P F (⟨0,1⟩:Pair R) ⟨0,1⟩ h
  change e.1.c0=_ at e0
  change e.1.c1=_ at e1
  change 3*e.2.c1-m*e.1.c1+n*e.1.c0=_ at d0
  change e.1.c2=_ at e2
  change e.2.c2=_ at o2
  change f.1.c0=_ at f0
  change f.1.c1=_ at f1
  change 3*f.2.c1-1*f.1.c1+0*f.1.c0=_ at c0
  change f.1.c2=_ at f2
  change f.2.c2=_ at p2
  change 2*((h 2*m^2)*(3*e.2.c2-m*e.1.c2+n*e.1.c1)+(h 1*m^2-2*h 2*m*n)*
      (3*e.2.c1-m*e.1.c1+n*e.1.c0))+
      m*((k*m^2)*e.1.c1+((-4*h 0+6*h 1)*m^2-2*k*m*n)*e.1.c0)=
    m^3*D*(2*((h 2*1^2)*(3*f.2.c2-1*f.1.c2+0*f.1.c1)+(h 1*1^2-2*h 2*1*0)*
        (3*f.2.c1-1*f.1.c1+0*f.1.c0))+
      1*((k*1^2)*f.1.c1+((-4*h 0+6*h 1)*1^2-2*k*1*0)*f.1.c0))-
      144*(Lz*P)*(2*h 2)*r*(m^3*S+2*m^2*n*D)
  rw [d0,c0,e0,e1,e2,o2,f0,f1,f2,p2]
  dsimp only [D,S,r,k]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
