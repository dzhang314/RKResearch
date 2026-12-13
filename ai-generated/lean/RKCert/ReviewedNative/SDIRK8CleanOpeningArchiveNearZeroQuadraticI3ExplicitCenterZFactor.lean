module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact centred factorial transport for the explicit divided Z.
This leaf proves t*Zdiv=t³*J in an arbitrary commutative ring.
No cancellation in that ring or a truncated quotient is made. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open ArchiveQ0 (readTerminal)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

def quadraticI3ZExplicitValue (t m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) : R :=
  let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
  let E:=e.1.1+t*e.1.2
  quadraticI3ExplicitZTail h (t*m) (m-t*n) m E (3*e.2.2-m*e.1.2+n*E)

def quadraticI3ZExplicitTerminal (t : R) (h : Fin 3→R) (j : ℕ) : R :=
  t^2*h 0*(mass (j+1):R)+t*h 1*(mass (j+2):R)+2*h 2*(mass (j+3):R)

private theorem i3_z_explicit_eo_read (t m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let B:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
    let T:=quadraticI3ZExplicitTerminal t h
    let G:=fun U=>quadraticI3FinishOpeningsAt ⟨t*a.x,a.z⟩ ⟨t*b.x,b.z⟩ (quadraticI3SuffixHead B U)
    let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
    e.1.1+t*e.1.2=l*G T 1-(l-t*Q2)*G T 0 ∧
      e.2.1+t*e.2.2=((t*n)*l-m*(l-t*Q2))*G (fun j=>T (j+1)-t*T j) 0 := by
  let B:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
  let T:=quadraticI3ZExplicitTerminal t h
  let G:=fun U=>quadraticI3FinishOpeningsAt ⟨t*a.x,a.z⟩ ⟨t*b.x,b.z⟩ (quadraticI3SuffixHead B U)
  let w:=quadraticI3ExplicitWord4 a b Lx Lz P F
  let C0:=quadraticI3ExplicitHead0 h
  let C1:=quadraticI3ExplicitHead1 t h
  let H0:=fun j=>C0 (j+1)
  let H1:=fun j=>C1 (j+1)-(C0 j+t*C1 j)
  let e (j : ℕ):=quadraticI3ExplicitRead t C0 C1 w j
  let f:=quadraticI3ExplicitRead t H0 H1 w 0
  have gT : T=(fun j=>C0 j+t*C1 j) := by
    funext j
    simp only [T,C0,C1,quadraticI3ZExplicitTerminal,quadraticI3ExplicitHead0,quadraticI3ExplicitHead1]
    ring
  have gH : (fun j=>T (j+1)-t*T j)=(fun j=>H0 j+t*H1 j) := by
    rw [gT]
    funext j
    change C0 (j+1)+t*C1 (j+1)-t*(C0 j+t*C1 j)=C0 (j+1)+t*(C1 (j+1)-(C0 j+t*C1 j))
    ring
  have eg (j : ℕ) : G T j=(e j).1+t*(e j).2 := by
    calc
      _=readTerminal t (quadraticI3ExplicitWord t w) T j :=
        (quadratic_I3_explicit_word4_read t Lx Lz P F a b T j).symm
      _=_ := by rw [gT]; exact quadratic_I3_explicit_read t C0 C1 w j
  have fg : G (fun j=>T (j+1)-t*T j) 0=f.1+t*f.2 := by
    calc
      _=readTerminal t (quadraticI3ExplicitWord t w) (fun j=>T (j+1)-t*T j) 0 :=
        (quadratic_I3_explicit_word4_read t Lx Lz P F a b _ 0).symm
      _=_ := by rw [gH]; exact quadratic_I3_explicit_read t H0 H1 w 0
  constructor
  · change l*((e 1).1-(e 0).1)+t*(l*((e 1).2-(e 0).2)+Q2*((e 0).1+t*(e 0).2))=
      l*G T 1-(l-t*Q2)*G T 0
    rw [eg 1,eg 0]
    ring
  · change (-(m*l))*f.1+t*((-(m*l))*f.2+(n*l+m*Q2)*(f.1+t*f.2))=
      ((t*n)*l-m*(l-t*Q2))*G (fun j=>T (j+1)-t*T j) 0
    rw [fg]
    ring

def quadraticI3CenterZCoeffs (k u : R) : Fin 3→R :=
  ![k^2*u,-2*k*u,u]

def quadraticI3CenterZMassShift (j : ℕ) : R := (mass (j+1):R)

private theorem i3_center_z_terminal_defect (t k u : R) (i : ℕ) (hi : i≤4) :
    let T:=quadraticI3ZExplicitTerminal t (quadraticI3CenterZCoeffs k u)
    ((i+4:ℕ):R)*T (i+1)-(1-k*t)*T i=t^3*u*k^3*quadraticI3CenterZMassShift i := by
  interval_cases i <;>
    norm_num [quadraticI3ZExplicitTerminal,quadraticI3CenterZCoeffs,
      quadraticI3CenterZMassShift,mass,Nat.factorial] <;> ring

private theorem i3_center_z_suffix_defect (t k u : R) (S : Fin 3→R) (j : ℕ) (hj : j≤2) :
    let T:=quadraticI3ZExplicitTerminal t (quadraticI3CenterZCoeffs k u)
    ((j+1:ℕ):R)*quadraticI3SuffixHead S T (j+1)+3*quadraticI3SuffixHead S (fun i=>T (i+1)) j-
      (1-k*t)*quadraticI3SuffixHead S T j=
      t^3*u*k^3*quadraticI3SuffixHead S (quadraticI3CenterZMassShift (R:=R)) j := by
  let T:=quadraticI3ZExplicitTerminal t (quadraticI3CenterZCoeffs k u)
  let F (i : ℕ):=((i+4:ℕ):R)*T (i+1)-(1-k*t)*T i
  have fx (i : ℕ) (hi : i≤4) : F i=t^3*u*k^3*quadraticI3CenterZMassShift i :=
    i3_center_z_terminal_defect t k u i hi
  change ((j+1:ℕ):R)*quadraticI3SuffixHead S T (j+1)+3*quadraticI3SuffixHead S (fun i=>T (i+1)) j-
    (1-k*t)*quadraticI3SuffixHead S T j=_
  calc
    _=((j+1:ℕ):R)*((j+2:ℕ):R)*S 0*F (j+2)-((j+1:ℕ):R)*S 1*F (j+1)+S 2*F j := by
      interval_cases j <;> norm_num [F,quadraticI3SuffixHead] <;> ring
    _=_ := by
      rw [fx (j+2) (by omega),fx (j+1) (by omega),fx j (by omega)]
      simp only [quadraticI3SuffixHead]
      ring

def quadraticI3CenterZCarrier (t k u m n l Lx Lz P F : R) (a b : Pair R) : R :=
  let D:=a.z*b.z
  let s:=a.x*b.z+a.z*b.x
  let p:=a.x*b.x
  let S:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
  let T:=quadraticI3ZExplicitTerminal t (quadraticI3CenterZCoeffs k u)
  let G:=quadraticI3FinishOpeningsAt ⟨t*a.x,a.z⟩ ⟨t*b.x,b.z⟩ (quadraticI3SuffixHead S T)
  let E:=l*(G 1-(1-(k+3)*t)*G 0)
  let J:=quadraticI3SuffixHead S (quadraticI3CenterZMassShift (R:=R))
  2*u*((m-t*n-k*(t*m))^2*(-m+t*(n+(k+3)*m))*l*u*k^3*
    (2*D*J 2-t*s*J 1+t^2*p*J 0)-k^3*m^3*E)

theorem quadratic_I3_center_Z_exact (t k u m n l Lx Lz P F : R) (a b : Pair R) :
    t*quadraticI3ZExplicitValue t m n l ((k+3)*l) Lx Lz P F a b (quadraticI3CenterZCoeffs k u)=
      t^3*quadraticI3CenterZCarrier t k u m n l Lx Lz P F a b := by
  let h:=quadraticI3CenterZCoeffs k u
  let Q2:=(k+3)*l
  let S:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
  let T:=quadraticI3ZExplicitTerminal t h
  let U:=fun j=>T (j+1)-t*T j
  let V:=fun j=>T (j+1)
  let G:=fun A=>quadraticI3FinishOpeningsAt ⟨t*a.x,a.z⟩ ⟨t*b.x,b.z⟩ (quadraticI3SuffixHead S A)
  let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
  let E:=e.1.1+t*e.1.2
  let O:=e.2.1+t*e.2.2
  let B:=G T 1-(1-(k+3)*t)*G T 0
  let c:=-m+t*(n+(k+3)*m)
  let q:=t*m
  let y:=m-t*n
  let δ:=3*e.2.2-m*e.1.2+n*E
  have eg := i3_z_explicit_eo_read t m n l Q2 Lx Lz P F a b h
  have eE : E=l*B := by
    have ee : E=l*G T 1-(l-t*Q2)*G T 0 := eg.1
    rw [ee]
    dsimp only [Q2,B]
    ring
  have eO : O=l*c*G U 0 := by
    have eo : O=((t*n)*l-m*(l-t*Q2))*G U 0 := eg.2
    rw [eo]
    dsimp only [Q2,c]
    ring
  have head : 3*e.2.1=m*e.1.1 := by
    have e0:=quadratic_I3_explicit_eo_zero_face t m n l Q2 Lx Lz P F a b h
    have hE : e.1.1=_ := e0.1
    have hO : e.2.1=_ := e0.2
    rw [hE,hO]
    ring
  have ed : 3*O-(y-(k+3)*q)*E=t*(δ+(k+3)*m*E) := by
    calc
      _=(3*e.2.1-m*e.1.1)+t*(δ+(k+3)*m*E) := by
        simp only [O,y,q,E,δ]
        ring
      _=_ := by rw [head,sub_self,zero_add]
  have base :
      t*quadraticI3ZExplicitValue t m n l Q2 Lx Lz P F a b h=
        2*u*((y-k*q)^2*(3*O-(y-(k+3)*q)*E)-k^3*q^3*E) := by
    rw [ed]
    change t*quadraticI3ExplicitZTail h q y m E δ=_
    have h0 : h 0=k^2*u := rfl
    have h1 : h 1= -2*k*u := rfl
    have h2 : h 2=u := rfl
    simp only [quadraticI3ExplicitZTail,h0,h1,h2,q]
    ring
  have trio : 3*O-(y-(k+3)*q)*E=l*c*(3*G U 0+B) := by
    rw [eE,eO]
    simp only [y,q,c]
    ring
  let J:=quadraticI3SuffixHead S (quadraticI3CenterZMassShift (R:=R))
  let L (j : ℕ):=((j+1:ℕ):R)*quadraticI3SuffixHead S T (j+1)+3*quadraticI3SuffixHead S V j-
    (1-k*t)*quadraticI3SuffixHead S T j
  have lfit (j : ℕ) (hj : j≤2) : L j=t^3*u*k^3*J j :=
    i3_center_z_suffix_defect t k u S j hj
  have hh (j : ℕ) : quadraticI3SuffixHead S U j=
      quadraticI3SuffixHead S V j-t*quadraticI3SuffixHead S T j := by
    simp only [U,V,quadraticI3SuffixHead]
    ring
  have br : 3*G U 0+B=t^3*u*k^3*
      (2*(a.z*b.z)*J 2-t*(a.x*b.z+a.z*b.x)*J 1+t^2*(a.x*b.x)*J 0) := by
    calc
      _=2*(a.z*b.z)*L 2-t*(a.x*b.z+a.z*b.x)*L 1+t^2*(a.x*b.x)*L 0 := by
        norm_num [G,B,quadraticI3FinishOpeningsAt,hh,L] <;> ring
      _=_ := by rw [lfit 2 (by decide),lfit 1 (by decide),lfit 0 (by decide)]; ring
  change t*quadraticI3ZExplicitValue t m n l Q2 Lx Lz P F a b h=_
  rw [base,trio,br]
  change 2*u*((y-k*q)^2*(l*c*(t^3*u*k^3*(2*(a.z*b.z)*J 2-
    t*(a.x*b.z+a.z*b.x)*J 1+t^2*(a.x*b.x)*J 0)))-k^3*q^3*E)=
    t^3*(2*u*((y-k*q)^2*c*l*u*k^3*(2*(a.z*b.z)*J 2-
    t*(a.x*b.z+a.z*b.x)*J 1+t^2*(a.x*b.x)*J 0)-k^3*m^3*(l*B)))
  rw [eE]
  simp only [q]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
