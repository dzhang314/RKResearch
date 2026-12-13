module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeWord
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact ordinary E/O splitting and the common characteristic-free
zero face of 3 O - y E. The additional factor t in both Z rows is
constructed by identities, never cancelled in the time quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open ArchiveQ0 (readTerminal)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

def quadraticI3ExplicitWord4 (a b : Pair R) (Lx Lz P F : R) :
    List (Option (QuadraticI3ExplicitMark R)) :=
  [some ⟨0,a.x,a.z⟩,some ⟨0,b.x,b.z⟩,some ⟨0,Lx,Lz⟩,some ⟨P,F-4*P,P⟩]

def quadraticI3ExplicitHead0 (h : Fin 3→R) (j : ℕ) : R :=
  2*h 2*(mass (j+3):R)

def quadraticI3ExplicitHead1 (t : R) (h : Fin 3→R) (j : ℕ) : R :=
  t*h 0*(mass (j+1):R)+h 1*(mass (j+2):R)

def quadraticI3ExplicitEO (t m n l Q2 Lx Lz P F : R) (a b : Pair R)
    (h : Fin 3→R) : (R×R)×(R×R) :=
  let w:=quadraticI3ExplicitWord4 a b Lx Lz P F
  let B:=quadraticI3ExplicitHead0 h
  let C:=quadraticI3ExplicitHead1 t h
  let e0:=quadraticI3ExplicitRead t B C w 0
  let e1:=quadraticI3ExplicitRead t B C w 1
  let f:=quadraticI3ExplicitRead t (fun j=>B (j+1)) (fun j=>C (j+1)-(B j+t*C j)) w 0
  let k:= -(m*l)
  let k':=n*l+m*Q2
  ⟨⟨l*(e1.1-e0.1),l*(e1.2-e0.2)+Q2*(e0.1+t*e0.2)⟩,
    ⟨k*f.1,k*f.2+k'*(f.1+t*f.2)⟩⟩

theorem quadratic_I3_explicit_word4_read (t Lx Lz P F : R) (a b : Pair R) (T : ℕ→R) (j : ℕ) :
    readTerminal t (quadraticI3ExplicitWord t (quadraticI3ExplicitWord4 a b Lx Lz P F)) T j=
      quadraticI3FinishOpeningsAt ⟨t*a.x,a.z⟩ ⟨t*b.x,b.z⟩
        (quadraticI3SuffixHead (quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)) T) j := by
  have e : P+t*(F-4*P)=(1-4*t)*P+t*F := by ring
  change readTerminal t [some ⟨0+t*a.x,a.z⟩,some ⟨0+t*b.x,b.z⟩,
    some ⟨0+t*Lx,Lz⟩,some ⟨P+t*(F-4*P),P⟩] T j=_
  simp only [zero_add,e]
  rw [quadratic_I3_finish_openings_at t]
  rw [show readTerminal t [some ⟨t*Lx,Lz⟩,some ⟨(1-4*t)*P+t*F,P⟩] T=
      quadraticI3SuffixHead (quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)) T from
    funext (quadratic_I3_mass_defect_suffix_read t Lx Lz P F T)]

theorem quadratic_I3_explicit_eo_read (t d m n l Q2 Lx Lz P F : R) (a b : Pair R)
    (V : Fin 6→R) :
    let h:=quadraticI3GradedRearCubic d V
    let S:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
    let T:=quadraticI3GradedTerminalHead t d V
    let G:=fun U=>quadraticI3FinishOpeningsAt ⟨t*a.x,a.z⟩ ⟨t*b.x,b.z⟩ (quadraticI3SuffixHead S U)
    let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
    l*G T 1-(l-t*Q2)*G T 0=e.1.1+t*e.1.2 ∧
      ((t*n)*l-m*(l-t*Q2))*G (fun j=>T (j+1)-t*T j) 0=e.2.1+t*e.2.2 := by
  let h:=quadraticI3GradedRearCubic d V
  let S:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
  let T:=quadraticI3GradedTerminalHead t d V
  let G:=fun U=>quadraticI3FinishOpeningsAt ⟨t*a.x,a.z⟩ ⟨t*b.x,b.z⟩ (quadraticI3SuffixHead S U)
  let w:=quadraticI3ExplicitWord4 a b Lx Lz P F
  let B:=quadraticI3ExplicitHead0 h
  let C:=quadraticI3ExplicitHead1 t h
  let X:=fun j=>B (j+1)
  let Y:=fun j=>C (j+1)-(B j+t*C j)
  let e (j : ℕ):=quadraticI3ExplicitRead t B C w j
  let f:=quadraticI3ExplicitRead t X Y w 0
  have hT : T=(fun j=>B j+t*C j) := by
    funext j
    simp only [T,B,C,quadraticI3GradedTerminalHead,quadraticI3ExplicitHead0,quadraticI3ExplicitHead1,h]
    ring
  have hh : (fun j=>T (j+1)-t*T j)=(fun j=>X j+t*Y j) := by
    funext j
    rw [hT]
    change B (j+1)+t*C (j+1)-t*(B j+t*C j)=B (j+1)+t*(C (j+1)-(B j+t*C j))
    ring
  have ee (j : ℕ) : G T j=(e j).1+t*(e j).2 := by
    calc
      _=readTerminal t (quadraticI3ExplicitWord t w) T j :=
        (quadratic_I3_explicit_word4_read t Lx Lz P F a b T j).symm
      _=_ := by rw [hT]; exact quadratic_I3_explicit_read t B C w j
  have ff : G (fun j=>T (j+1)-t*T j) 0=f.1+t*f.2 := by
    calc
      _=readTerminal t (quadraticI3ExplicitWord t w) (fun j=>T (j+1)-t*T j) 0 :=
        (quadratic_I3_explicit_word4_read t Lx Lz P F a b _ 0).symm
      _=_ := by rw [hh]; exact quadratic_I3_explicit_read t X Y w 0
  constructor
  · change l*G T 1-(l-t*Q2)*G T 0=
      l*((e 1).1-(e 0).1)+t*(l*((e 1).2-(e 0).2)+Q2*((e 0).1+t*(e 0).2))
    rw [ee 1,ee 0]
    ring
  · change ((t*n)*l-m*(l-t*Q2))*G (fun j=>T (j+1)-t*T j) 0=
      (-(m*l))*f.1+t*((-(m*l))*f.2+(n*l+m*Q2)*(f.1+t*f.2))
    rw [ff]
    ring

theorem quadratic_I3_explicit_eo_zero_face (t m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
    e.1.1=72*l*a.z*b.z*Lz*P*(2*h 2) ∧
      e.2.1=24*m*l*a.z*b.z*Lz*P*(2*h 2) := by
  constructor <;>
    norm_num [quadraticI3ExplicitEO,quadratic_I3_explicit_read_head,
      quadraticI3ExplicitHead0,quadraticI3ExplicitWord,quadraticI3ExplicitWord4,
      quadraticI3ExplicitPair,readTerminal,mass,Nat.factorial] <;> ring

def quadraticI3ExplicitZTail (h : Fin 3→R) (q y m E delta : R) : R :=
  2*(h 0*q^2+h 1*q*y+h 2*y^2)*delta+
    m*(6*h 0*q^2+(-4*h 0+6*h 1)*q*y+(-h 1+6*h 2)*y^2)*E

theorem quadratic_I3_explicit_Z_factor (t d m n E0 E1 O0 O1 : R) (V : Fin 6→R)
    (head : 3*O0=m*E0) :
    let q:=t*m
    let y:=m-t*n
    let E:=E0+t*E1
    let O:=O0+t*O1
    quadraticI3GradedZE d V q y E O=
      t*quadraticI3ExplicitZTail (quadraticI3GradedRearCubic d V) q y m E (3*O1-m*E1+n*E) := by
  let q:=t*m
  let y:=m-t*n
  let E:=E0+t*E1
  let O:=O0+t*O1
  let delta:=3*O1-m*E1+n*E
  let h:=quadraticI3GradedRearCubic d V
  have hd : 3*O-y*E=t*delta := by
    calc
      _=(3*O0-m*E0)+t*delta := by dsimp only [O,y,E,delta]; ring
      _=_ := by rw [head,sub_self,zero_add]
  have hf : quadraticI3GradedZE d V q y E O=
      2*(h 0*q^2+h 1*q*y+h 2*y^2)*(3*O-y*E)+
        q*(6*h 0*q^2+(-4*h 0+6*h 1)*q*y+(-h 1+6*h 2)*y^2)*E := by
    simp only [quadraticI3GradedZE,h]
    ring
  change quadraticI3GradedZE d V q y E O=t*quadraticI3ExplicitZTail h q y m E delta
  rw [hf,hd]
  simp only [quadraticI3ExplicitZTail,q]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
