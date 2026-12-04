module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningTensorDegree
public import RKCert.ReviewedNative.SDIRK8FrontSectionChunkedBezoutGate

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing KroneckerSource SymmetricSource

def argE : Expr := .atom [0,1]
def horE (z : Expr) : List Expr→Expr
  | []=>.atom []
  | a::q=>.plus a (.times z (horE z q))
def scalarE (p : ZP) : Expr:=.atom [IntegerPolyRootReplay.eval p (3:ℤ)]
def tensorE (t : List (List ZP)) : Expr :=
  horE (.times argE argE) (t.map (fun q=>horE (.plus argE argE) (q.map scalarE)))

variable {R : Type*} [CommRing R]

theorem arg_value (x : R) : Packing.read x argE=x := by simp [argE,Packing.read,IntegerPolyRootReplay.eval]

theorem scalar_value (x : R) (p : ZP) :
    Packing.read x (scalarE p)=IntegerPolyRootReplay.eval p (3:R) := by
  have h:=Kronecker.map_horner (Int.castRingHom R) (3:ℤ) p
  simpa only [scalarE,Packing.read,IntegerPolyRootReplay.eval,mul_zero,add_zero,Int.coe_castRingHom,
    Int.cast_ofNat] using h

theorem hor_value (x : R) (z : Expr) (q : List Expr) :
    Packing.read x (horE z q)=horner (Packing.read x z) (q.map (Packing.read x)) := by
  induction q with
  | nil=>rfl
  | cons a t ih=>simp only [horE,Packing.read,horner,List.map_cons,ih]

theorem tensor_value (x : R) (t : List (List ZP)) :
    Packing.read x (tensorE t)=tensorValue (3:R) (x+x) (x*x) t := by
  simp only [tensorE,tensorValue,hor_value,List.map_map,Function.comp_def,Packing.read,arg_value,scalar_value]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
