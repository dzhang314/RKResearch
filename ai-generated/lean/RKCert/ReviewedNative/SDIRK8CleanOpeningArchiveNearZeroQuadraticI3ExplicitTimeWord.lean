module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeRows
import Mathlib.Tactic.Ring

@[expose] public section

/-! An exact explicit-time split of the old marked word. Its two
components encode B + t C, not a differentiation of any paid tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open ArchiveQ0 (readTerminal)

structure QuadraticI3ExplicitMark (R : Type*) where
  x0 : R
  x1 : R
  z : R

variable {R U : Type*} [CommRing R] [CommRing U]

def quadraticI3ExplicitPair (t : R) (p : QuadraticI3ExplicitMark R) : Pair R :=
  ⟨p.x0+t*p.x1,p.z⟩

def quadraticI3ExplicitWord (t : R) (w : List (Option (QuadraticI3ExplicitMark R))) :
    List (Option (Pair R)) :=
  w.map (Option.map (quadraticI3ExplicitPair t))

def quadraticI3ExplicitStep (t : R) (p : Option (QuadraticI3ExplicitMark R))
    (F : ℕ→R×R) (j : ℕ) : R×R :=
  let a:=F j
  let b:=F (j+1)
  match p with
  | none=>⟨b.1,b.2-(a.1+t*a.2)⟩
  | some r=>⟨((j+1:ℕ):R)*r.z*b.1-r.x0*a.1,
      ((j+1:ℕ):R)*r.z*b.2-r.x0*a.2-r.x1*(a.1+t*a.2)⟩

def quadraticI3ExplicitRead (t : R) (B C : ℕ→R) :
    List (Option (QuadraticI3ExplicitMark R)) → (ℕ→R×R)
  | []=>fun j=>⟨B j,C j⟩
  | p::w=>quadraticI3ExplicitStep t p (quadraticI3ExplicitRead t B C w)

theorem quadratic_I3_explicit_read (t : R) (B C : ℕ→R)
    (w : List (Option (QuadraticI3ExplicitMark R))) (j : ℕ) :
    readTerminal t (quadraticI3ExplicitWord t w) (fun k=>B k+t*C k) j=
      (quadraticI3ExplicitRead t B C w j).1+t*(quadraticI3ExplicitRead t B C w j).2 := by
  induction w generalizing j with
  | nil=>rfl
  | cons p w ih=>
    change readTerminal t (Option.map (quadraticI3ExplicitPair t) p::quadraticI3ExplicitWord t w)
      (fun k=>B k+t*C k) j=_
    cases p with
    | none=>
      simp only [Option.map_none,readTerminal,ih,quadraticI3ExplicitRead,quadraticI3ExplicitStep]
      ring
    | some r=>
      simp only [Option.map_some,readTerminal,ih,quadraticI3ExplicitRead,quadraticI3ExplicitStep,
        quadraticI3ExplicitPair]
      ring

theorem quadratic_I3_explicit_read_head (t : R) (B C : ℕ→R)
    (w : List (Option (QuadraticI3ExplicitMark R))) (j : ℕ) :
    (quadraticI3ExplicitRead t B C w j).1=readTerminal 0 (quadraticI3ExplicitWord 0 w) B j := by
  induction w generalizing j with
  | nil=>rfl
  | cons p w ih=>
    change (quadraticI3ExplicitRead t B C (p::w) j).1=
      readTerminal 0 (Option.map (quadraticI3ExplicitPair 0) p::quadraticI3ExplicitWord 0 w) B j
    cases p with
    | none=>simp only [quadraticI3ExplicitRead,quadraticI3ExplicitStep,Option.map_none,
        readTerminal,zero_mul,sub_zero,ih]
    | some r=>simp only [quadraticI3ExplicitRead,quadraticI3ExplicitStep,Option.map_some,
        readTerminal,quadraticI3ExplicitPair,zero_mul,add_zero,ih]

def quadraticI3ExplicitMarkMap (m : R→+*U) (p : QuadraticI3ExplicitMark R) :
    QuadraticI3ExplicitMark U :=
  ⟨m p.x0,m p.x1,m p.z⟩

theorem quadratic_I3_explicit_read_map (m : R→+*U) (t : R) (B C : ℕ→R)
    (w : List (Option (QuadraticI3ExplicitMark R))) (j : ℕ) :
    (m (quadraticI3ExplicitRead t B C w j).1,m (quadraticI3ExplicitRead t B C w j).2)=
      quadraticI3ExplicitRead (m t) (fun k=>m (B k)) (fun k=>m (C k))
        (w.map (Option.map (quadraticI3ExplicitMarkMap m))) j := by
  induction w generalizing j with
  | nil=>rfl
  | cons p w ih=>
    have h0 (k : ℕ) :
        m (quadraticI3ExplicitRead t B C w k).1=
          (quadraticI3ExplicitRead (m t) (fun j=>m (B j)) (fun j=>m (C j))
            (w.map (Option.map (quadraticI3ExplicitMarkMap m))) k).1 :=
      congrArg Prod.fst (ih k)
    have h1 (k : ℕ) :
        m (quadraticI3ExplicitRead t B C w k).2=
          (quadraticI3ExplicitRead (m t) (fun j=>m (B j)) (fun j=>m (C j))
            (w.map (Option.map (quadraticI3ExplicitMarkMap m))) k).2 :=
      congrArg Prod.snd (ih k)
    cases p with
    | none=>
      simp only [List.map_cons,Option.map_none,quadraticI3ExplicitRead,quadraticI3ExplicitStep,
        map_sub,map_add,map_mul,h0,h1]
    | some r=>
      simp only [List.map_cons,Option.map_some,quadraticI3ExplicitRead,quadraticI3ExplicitStep,
        quadraticI3ExplicitMarkMap,map_sub,map_add,map_mul,map_natCast,h0,h1]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
