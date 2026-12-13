module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeSecondWord
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCoreZHead
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two slots of the exact E/O tail, with common suffix
contractions. The coefficients of the tapes are still abstract. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open IntegralWord (mass)
variable {R : Type*} [CommRing R]

def quadraticI3ExplicitEOThree (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    QuadraticI3ThreeTime R × QuadraticI3ThreeTime R :=
  let w:=quadraticI3ExplicitWord4 a b Lx Lz P F
  let B:=quadraticI3ExplicitHead0 h
  let C:=fun j=>h 1*(mass (j+2):R)
  let D:=fun j=>h 0*(mass (j+1):R)
  let e0:=quadraticI3ThreeTimeRead B C D w 0
  let e1:=quadraticI3ThreeTimeRead B C D w 1
  let f:=quadraticI3ThreeTimeRead (fun j=>B (j+1)) (fun j=>C (j+1)-B j) (fun j=>D (j+1)-C j) w 0
  let k:= -(m*l)
  let k':=n*l+m*Q2
  ⟨⟨l*(e1.c0-e0.c0),l*(e1.c1-e0.c1)+Q2*e0.c0,l*(e1.c2-e0.c2)+Q2*e0.c1⟩,
    ⟨k*f.c0,k*f.c1+k'*f.c0,k*f.c2+k'*f.c1⟩⟩

theorem quadratic_I3_eo_tail_two_time (t m n l Q2 Lx Lz P F : R) (nil : t^2=0)
    (a b : Pair R) (h : Fin 3→R) :
    let q:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
    quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h=
      ((q.1.c0,q.1.c1+t*q.1.c2),(q.2.c0,q.2.c1+t*q.2.c2)) := by
  let w:=quadraticI3ExplicitWord4 a b Lx Lz P F
  let B:=quadraticI3ExplicitHead0 h
  let C:=fun j=>h 1*(mass (j+2):R)
  let D:=fun j=>h 0*(mass (j+1):R)
  let H0:=fun j=>B (j+1)
  let H1:=fun j=>C (j+1)-B j
  let H2:=fun j=>D (j+1)-C j
  let e (j : ℕ):=quadraticI3ThreeTimeRead B C D w j
  let f:=quadraticI3ThreeTimeRead H0 H1 H2 w 0
  let k:= -(m*l)
  let k':=n*l+m*Q2
  have hC : (quadraticI3ExplicitHead1 t h)=(fun j=>C j+t*D j) := by
    funext j
    simp only [quadraticI3ExplicitHead1,C,D]
    ring
  have hH : (fun j=>quadraticI3ExplicitHead1 t h (j+1)-(B j+t*quadraticI3ExplicitHead1 t h j))=
      (fun j=>H1 j+t*H2 j) := by
    rw [hC]
    funext j
    exact quadratic_I3_two_time_hop t nil _ _ _ _ _
  have ee (j : ℕ) :
      quadraticI3ExplicitRead t B (quadraticI3ExplicitHead1 t h) w j=((e j).c0,(e j).c1+t*(e j).c2) := by
    rw [hC]
    exact quadratic_I3_explicit_read_two_time t nil B C D w j
  have ff : quadraticI3ExplicitRead t H0
      (fun j=>quadraticI3ExplicitHead1 t h (j+1)-(B j+t*quadraticI3ExplicitHead1 t h j)) w 0=
        (f.c0,f.c1+t*f.c2) := by
    rw [hH]
    exact quadratic_I3_explicit_read_two_time t nil H0 H1 H2 w 0
  let e0:=quadraticI3ExplicitRead t B (quadraticI3ExplicitHead1 t h) w 0
  let e1:=quadraticI3ExplicitRead t B (quadraticI3ExplicitHead1 t h) w 1
  let o:=quadraticI3ExplicitRead t H0
    (fun j=>quadraticI3ExplicitHead1 t h (j+1)-(B j+t*quadraticI3ExplicitHead1 t h j)) w 0
  have cut (a b c : R) : a+t*(b+t*c)=a+t*b := by
    calc
      _=a+t*b+t^2*c := by ring
      _=_ := by rw [nil,zero_mul,add_zero]
  change ((l*(e1.1-e0.1),l*(e1.2-e0.2)+Q2*(e0.1+t*e0.2)),
      (k*o.1,k*o.2+k'*(o.1+t*o.2)))=
    ((l*((e 1).c0-(e 0).c0),
        (l*((e 1).c1-(e 0).c1)+Q2*(e 0).c0)+t*(l*((e 1).c2-(e 0).c2)+Q2*(e 0).c1)),
      (k*f.c0,(k*f.c1+k'*f.c0)+t*(k*f.c2+k'*f.c1)))
  simp only [e0,e1,o,ee,ff,cut]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change l*((e 1).c1+t*(e 1).c2-((e 0).c1+t*(e 0).c2))+Q2*((e 0).c0+t*(e 0).c1)=_
      ring
  · apply Prod.ext
    · rfl
    · change k*(f.c1+t*f.c2)+k'*(f.c0+t*f.c1)=_
      ring

theorem quadratic_I3_eo_three_low_faces (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let e:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
    let q:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
    e=((q.1.c0,q.1.c1),(q.2.c0,q.2.c1)) := by
  simpa only [zero_mul,add_zero] using quadratic_I3_eo_tail_two_time 0 m n l Q2 Lx Lz P F
    (by simp) a b h

theorem quadratic_I3_eo_three_high_faces (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let e:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
    let B:=Lz*P
    let A:=Lx*P
    let J:= -4*B+A+Lz*F
    let Y:= -4*A+Lx*F
    let D:=a.z*b.z
    let s:=a.x*b.z+a.z*b.x
    let f:=a.x*b.x
    let H:=h 1
    let U:=2*h 2
    e.1.c2=l*(D*(672*B*h 0+672*J*H-1344*A*H-336*Y*U)+
        s*(-672*B*H-336*J*U+1008*A*U)+672*f*B*U)+
      Q2*(D*(-672*B*H-336*J*U+672*A*U)+336*s*B*U) ∧
    e.2.c2= -(m*l)*(D*(-672*B*h 0+672*B*H-336*J*H+336*J*U+672*A*H-672*A*U+112*Y*U)+
        s*(336*B*H-336*B*U+112*J*U-336*A*U)-224*f*B*U)+
      (n*l+m*Q2)*(D*(-144*B*H+144*B*U-48*J*U+112*A*U)+64*s*B*U) := by
  constructor <;>
    norm_num [quadraticI3ExplicitEOThree,quadraticI3ExplicitWord4,quadraticI3ThreeTimeRead,
      quadraticI3ThreeTimeStep,quadraticI3ExplicitHead0,mass,Nat.factorial] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
