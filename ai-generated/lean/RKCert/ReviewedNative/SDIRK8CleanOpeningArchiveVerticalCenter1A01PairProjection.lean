module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01Stencil
import Mathlib.Tactic.Ring

@[expose] public section

/-! Decomposable evaluation of the six A01 stencil columns. Each
front moment can be shared by e12, e02, and the centered J pair.
There is no coefficient computation in this module. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter1Sparse (e12 oneE02 oneRearJCore J_center_one)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

def a01PairVectors (p q : Vectors R) : Bool→Vectors R
  | false => p
  | true => q

def a01FrontMoment (g : R) (w : List (Option R)) (p : Vectors R) (j : Fin 4) : R :=
  dotFour p (fun i=>wordBasis g w i j)

def a01PairTable (g : R) (w : List (Option R))
    (f p : Bool→Vectors R) : Two R :=
  fun i j=>dotFour (p i) (a01FrontMoment g w (f j))

def a01Triple (m t n : Two R) : Segre.Col R :=
  ⟨detTwo t,polar m t,polar n t⟩

def a01PairProjection (g : R) (f p : Bool→Vectors R) : Segre.Col R :=
  a01Triple (a01PairTable g [] f p) (a01PairTable g [none] f p)
    (a01PairTable g [some 0] f p)

theorem a01_pair_projection (g : R) (f p : Bool→Vectors R) :
    a01PairProjection g f p=
      Y g (view (f false) (f true)) (view (p false) (p true)) := by
  change a01Triple (pairTable (wordBasis g []) f p)
    (pairTable (wordBasis g [none]) f p) (pairTable (wordBasis g [some 0]) f p)=_
  simp only [a01Triple,det_pairTable,polar_pairTable,Y]

def a01E02Pair : Bool→Vectors R := a01PairVectors ![1,0,0,0] ![0,0,1,0]
def a01E12Pair : Bool→Vectors R := a01PairVectors ![0,1,0,0] ![0,0,1,0]
def a01J1Pair (g : R) : Bool→Vectors R :=
  a01PairVectors ![-g^3,0,0,1] ![0,g,-1,0]

theorem a01_pair_table_e02 (g : R) (w : List (Option R))
    (f : Bool→Vectors R) (i j : Bool) :
    a01PairTable g w f a01E02Pair i j=
      a01FrontMoment g w (f j) (if i then 2 else 0) := by
  cases i <;> simp [a01PairTable,a01E02Pair,a01PairVectors,dotFour]

theorem a01_pair_table_e12 (g : R) (w : List (Option R))
    (f : Bool→Vectors R) (i j : Bool) :
    a01PairTable g w f a01E12Pair i j=
      a01FrontMoment g w (f j) (if i then 2 else 1) := by
  cases i <;> simp [a01PairTable,a01E12Pair,a01PairVectors,dotFour]

theorem a01_pair_table_J1 (g : R) (w : List (Option R))
    (f : Bool→Vectors R) (i j : Bool) :
    a01PairTable g w f (a01J1Pair g) i j=
      if i then g*a01FrontMoment g w (f j) 1-a01FrontMoment g w (f j) 2
      else -(g^3)*a01FrontMoment g w (f j) 0+a01FrontMoment g w (f j) 3 := by
  cases i <;> simp [a01PairTable,a01J1Pair,a01PairVectors,dotFour]; ring

theorem a01_pair_centered_J (g : R) (f : Bool→Vectors R) :
    Y g (view (f false) (f true)) (J g (1:R))=
      scale (4:R) (a01PairProjection g f (a01J1Pair g)) := by
  rw [J_center_one,Y_scale_right,a01_pair_projection]
  rfl

theorem a01_pair_J_e02 (g u : R) :
    Y g (J g u) oneE02=
      scale (4:R) (a01PairProjection g (a01PairVectors (baseHop g) (reducedClock g u))
        a01E02Pair) := by
  rw [J,Y_scale_left,a01_pair_projection]
  rfl

theorem a01_pair_W_e02 (g u : R) :
    Y g (W g u) oneE02=
      a01PairProjection g (a01PairVectors (rearHop g u) (rearHead g u)) a01E02Pair := by
  rw [a01_pair_projection]
  rfl

theorem a01_pair_J_e12 (g u : R) :
    Y g (J g u) e12=
      scale (4:R) (a01PairProjection g (a01PairVectors (baseHop g) (reducedClock g u))
        a01E12Pair) := by
  rw [J,Y_scale_left,a01_pair_projection]
  rfl

theorem a01_pair_W_e12 (g u : R) :
    Y g (W g u) e12=
      a01PairProjection g (a01PairVectors (rearHop g u) (rearHead g u)) a01E12Pair := by
  rw [a01_pair_projection]
  rfl

def a01WeightTable (row col : Bool→R) (s : R) (t : Two R) : Two R :=
  fun i j=>row i*col j*s*t i j

/-- The strict component gets two copies of the hop normalization
but each mixed component gets one. No scalar is cancelled. -/
theorem a01_triple_weight (row col : Bool→R) (d : R) (m t n : Two R) :
    a01Triple (a01WeightTable row col 1 m) (a01WeightTable row col d t)
      (a01WeightTable row col 1 n)=
    let K:=row false*row true*col false*col true
    ⟨(K*d^2)*detTwo t,(K*d)*polar m t,(K*d)*polar n t⟩ := by
  simp only [a01Triple,a01WeightTable,detTwo,polar,mul_one]
  congr 1 <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
