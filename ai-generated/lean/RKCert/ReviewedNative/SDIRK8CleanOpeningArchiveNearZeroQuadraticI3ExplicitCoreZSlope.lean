module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitEOSecond
import Mathlib.Tactic.Ring

@[expose] public section

/-! First explicit-time slope of the already divided Z.
The scalar centre conditions are used only after the slope
is separated, never assumed for the whole live tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
variable {R : Type*} [CommRing R]

def quadraticI3ExplicitZSlope (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) : R :=
  let e:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
  let d0:=3*e.2.c1-m*e.1.c1+n*e.1.c0
  let d1:=3*e.2.c2-m*e.1.c2+n*e.1.c1
  let s:= -h 1+6*h 2
  2*((h 2*m^2)*d1+(h 1*m^2-2*h 2*m*n)*d0)+
    m*((s*m^2)*e.1.c1+((-4*h 0+6*h 1)*m^2-2*s*m*n)*e.1.c0)

theorem quadratic_I3_explicit_Z_two_time (t d m n l Q2 Lx Lz P F : R) (nil : t^2=0)
    (a b : Pair R) (forward : Fin 3→R) (V : Fin 6→R) :
    (quadraticI3ExplicitCoreRow t d m n l Q2 Lx Lz P F a b forward V).z=
      (quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b forward V).z+
        t*quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b (quadraticI3GradedRearCubic d V) := by
  let h:=quadraticI3GradedRearCubic d V
  let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
  let p:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
  let E:=e.1.1+t*e.1.2
  let delta:=3*e.2.2-m*e.1.2+n*E
  let d0:=3*p.2.c1-m*p.1.c1+n*p.1.c0
  let d1:=3*p.2.c2-m*p.1.c2+n*p.1.c1
  let q:=t*m
  let y:=m-t*n
  let s:= -h 1+6*h 2
  let A0:=h 2*m^2
  let A1:=h 1*m^2-2*h 2*m*n
  let B0:=s*m^2
  let B1:=(-4*h 0+6*h 1)*m^2-2*s*m*n
  have eh : e=((p.1.c0,p.1.c1+t*p.1.c2),(p.2.c0,p.2.c1+t*p.2.c2)) :=
    quadratic_I3_eo_tail_two_time t m n l Q2 Lx Lz P F nil a b h
  have hE : E=p.1.c0+t*p.1.c1 := by
    change e.1.1+t*e.1.2=_
    rw [eh]
    change p.1.c0+t*(p.1.c1+t*p.1.c2)=_
    calc
      _=p.1.c0+t*p.1.c1+t^2*p.1.c2 := by ring
      _=_ := by rw [nil,zero_mul,add_zero]
  have hdelta : delta=d0+t*d1 := by
    change 3*e.2.2-m*e.1.2+n*E=_
    rw [eh,hE]
    simp only [d0,d1]
    ring
  have hq : q^2=0 := by
    change (t*m)^2=0
    rw [mul_pow,nil,zero_mul]
  have hqy : q*y=t*m^2 := by
    change (t*m)*(m-t*n)=t*m^2
    calc
      _=t*m^2-t^2*m*n := by ring
      _=_ := by rw [nil,zero_mul,zero_mul,sub_zero]
  have hy : y^2=m^2+t*(-2*m*n) := by
    change (m-t*n)^2=_
    calc
      _=m^2+t*(-2*m*n)+t^2*n^2 := by ring
      _=_ := by rw [nil,zero_mul,add_zero]
  have hA : h 0*q^2+h 1*q*y+h 2*y^2=A0+t*A1 := by
    rw [mul_assoc (h 1),hq,hqy,hy]
    simp only [A0,A1]
    ring
  have hB : 6*h 0*q^2+(-4*h 0+6*h 1)*q*y+s*y^2=B0+t*B1 := by
    rw [mul_assoc (-4*h 0+6*h 1),hq,hqy,hy]
    simp only [B0,B1]
    ring
  let head:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
  have eh0 : head=((p.1.c0,p.1.c1),(p.2.c0,p.2.c1)) :=
    quadratic_I3_eo_three_low_faces m n l Q2 Lx Lz P F a b h
  have h0 : (quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b forward V).z=
      2*A0*d0+m*B0*p.1.c0 := by
    change quadraticI3ExplicitZTail h (0*m) (m-0*n) m (head.1.1+0*head.1.2)
      (3*head.2.2-m*head.1.2+n*(head.1.1+0*head.1.2))=_
    rw [eh0]
    simp only [zero_mul,add_zero,sub_zero,quadraticI3ExplicitZTail,A0,B0,d0,s]
    ring
  have hprodA : (h 0*q^2+h 1*q*y+h 2*y^2)*delta=
      A0*d0+t*(A0*d1+A1*d0) := by
    rw [hA,hdelta,quadratic_I3_two_time_product t nil]
  have hprodB : (6*h 0*q^2+(-4*h 0+6*h 1)*q*y+s*y^2)*E=
      B0*p.1.c0+t*(B0*p.1.c1+B1*p.1.c0) := by
    rw [hB,hE,quadratic_I3_two_time_product t nil]
  change 2*(h 0*q^2+h 1*q*y+h 2*y^2)*delta+m*(6*h 0*q^2+(-4*h 0+6*h 1)*q*y+s*y^2)*E=_
  rw [mul_assoc (2:R),mul_assoc m,hprodA,hprodB,h0]
  change 2*(A0*d0+t*(A0*d1+A1*d0))+m*(B0*p.1.c0+t*(B0*p.1.c1+B1*p.1.c0))=
    2*A0*d0+m*B0*p.1.c0+t*(2*(A0*d1+A1*d0)+m*(B0*p.1.c1+B1*p.1.c0))
  ring

theorem quadratic_I3_explicit_Z_centred_slope (m n l Q2 Lx Lz P F k : R) (a b : Pair R) (h : Fin 3→R)
    (hq : Q2=k*l) (hh : h 1=(3-k)*(2*h 2)) :
    quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h=
      528*m^3*a.z*b.z*l*(Lz*P)*(2*h 2)*(2*h 0-(k-3)^2*(2*h 2)) := by
  let e:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
  let p:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
  let B:=Lz*P
  let A:=Lx*P
  let J:= -4*B+A+Lz*F
  let D:=a.z*b.z
  let S:=a.x*b.z+a.z*b.x
  let U:=2*h 2
  have lo : e=((p.1.c0,p.1.c1),(p.2.c0,p.2.c1)) := quadratic_I3_eo_three_low_faces m n l Q2 Lx Lz P F a b h
  have he0:= (quadratic_I3_explicit_eo_zero_face 0 m n l Q2 Lx Lz P F a b h).1
  have he1:= (quadratic_I3_explicit_eo_tail_zero_face m n l Q2 Lx Lz P F a b h).1
  have hd0:= quadratic_I3_explicit_delta_zero_face m n l Q2 Lx Lz P F a b h
  change e.1.1=_ at he0
  change e.1.2=_ at he1
  change 3*e.2.2-m*e.1.2+n*e.1.1=_ at hd0
  rw [lo] at he0 he1 hd0
  change p.1.c0 = _ at he0
  change p.1.c1 = _ at he1
  change 3*p.2.c1-m*p.1.c1+n*p.1.c0 = _ at hd0
  have e0 : p.1.c0=72*l*D*B*U := by
    rw [he0]
    simp only [D,B,U]
    ring
  have e1 : p.1.c1=l*D*((864-432*k)*B*U+144*J*U-336*A*U)-192*l*S*B*U := by
    rw [he1,hq,hh]
    simp only [D,B,A,J,S,U]
    ring
  have d0 : 3*p.2.c1-m*p.1.c1+n*p.1.c0= -72*k*m*D*B*l*U := by
    rw [hd0,hq,hh]
    simp only [D,B,U]
    ring
  have high := quadratic_I3_eo_three_high_faces m n l Q2 Lx Lz P F a b h
  have d1 : 3*p.2.c2-m*p.1.c2+n*p.1.c1=
      D*m*l*(1344*B*h 0+(-6048+3168*k-240*k^2)*B*U-144*k*J*U+336*k*A*U)+
        192*k*m*l*S*B*U := by
    rw [high.1,high.2,e1,hq,hh]
    simp only [D,B,A,J,S,U]
    ring
  change 2*((h 2*m^2)*(3*p.2.c2-m*p.1.c2+n*p.1.c1)+
    (h 1*m^2-2*h 2*m*n)*(3*p.2.c1-m*p.1.c1+n*p.1.c0))+
    m*(((-h 1+6*h 2)*m^2)*p.1.c1+((-4*h 0+6*h 1)*m^2-2*(-h 1+6*h 2)*m*n)*p.1.c0)=_
  rw [d0,d1,e0,e1,hh]
  simp only [D,B,A,J,S,U]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
