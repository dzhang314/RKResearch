module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeWord
import Mathlib.Tactic.Ring

@[expose] public section

/-! Second explicit-time coefficients of the same marked word.
The result describes its existing tail modulo t², without choosing
a quotient of a numerical tape or cancelling the time variable. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

structure QuadraticI3ThreeTime (R : Type*) where
  c0 : R
  c1 : R
  c2 : R

variable {R : Type*} [CommRing R]

def quadraticI3ThreeTimeStep (p : Option (QuadraticI3ExplicitMark R))
    (T : ℕ→QuadraticI3ThreeTime R) (j : ℕ) : QuadraticI3ThreeTime R :=
  let a:=T j
  let b:=T (j+1)
  match p with
  | none=>⟨b.c0,b.c1-a.c0,b.c2-a.c1⟩
  | some r=>
    let k:=((j+1:ℕ):R)*r.z
    ⟨k*b.c0-r.x0*a.c0,k*b.c1-r.x0*a.c1-r.x1*a.c0,k*b.c2-r.x0*a.c2-r.x1*a.c1⟩

def quadraticI3ThreeTimeRead (B C D : ℕ→R) :
    List (Option (QuadraticI3ExplicitMark R)) → (ℕ→QuadraticI3ThreeTime R)
  | []=>fun j=>⟨B j,C j,D j⟩
  | p::w=>quadraticI3ThreeTimeStep p (quadraticI3ThreeTimeRead B C D w)

theorem quadratic_I3_two_time_product (t : R) (nil : t^2=0) (a b c d : R) :
    (a+t*b)*(c+t*d)=a*c+t*(a*d+b*c) := by
  calc
    _=a*c+t*(a*d+b*c)+t^2*b*d := by ring
    _=_ := by rw [nil,zero_mul,zero_mul,add_zero]

theorem quadratic_I3_two_time_hop (t : R) (nil : t^2=0) (a0 a1 a2 b1 b2 : R) :
    b1+t*b2-(a0+t*(a1+t*a2))=(b1-a0)+t*(b2-a1) := by
  calc
    _=(b1-a0)+t*(b2-a1)-t^2*a2 := by ring
    _=_ := by rw [nil,zero_mul,sub_zero]

private theorem i3_two_time_mark (t : R) (nil : t^2=0) (k x0 x1 a0 a1 a2 b1 b2 : R) :
    k*(b1+t*b2)-x0*(a1+t*a2)-x1*(a0+t*(a1+t*a2))=
      (k*b1-x0*a1-x1*a0)+t*(k*b2-x0*a2-x1*a1) := by
  calc
    _=(k*b1-x0*a1-x1*a0)+t*(k*b2-x0*a2-x1*a1)-t^2*x1*a2 := by ring
    _=_ := by rw [nil,zero_mul,zero_mul,sub_zero]

theorem quadratic_I3_explicit_read_two_time (t : R) (nil : t^2=0) (B C D : ℕ→R)
    (w : List (Option (QuadraticI3ExplicitMark R))) (j : ℕ) :
    let p:=quadraticI3ThreeTimeRead B C D w j
    quadraticI3ExplicitRead t B (fun k=>C k+t*D k) w j=(p.c0,p.c1+t*p.c2) := by
  induction w generalizing j with
  | nil=>rfl
  | cons p w ih=>
    cases p with
    | none=>
      simp only [quadraticI3ExplicitRead,quadraticI3ExplicitStep,quadraticI3ThreeTimeRead,quadraticI3ThreeTimeStep,ih]
      rw [quadratic_I3_two_time_hop t nil]
    | some r=>
      simp only [quadraticI3ExplicitRead,quadraticI3ExplicitStep,quadraticI3ThreeTimeRead,quadraticI3ThreeTimeStep,ih]
      rw [i3_two_time_mark t nil]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
