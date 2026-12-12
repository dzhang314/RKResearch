module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CompactMomentModelRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ColumnCollect

@[expose] public section

/-! A single compact symbolic expression for the centered
three-pole scalar. The first two columns use the same three
verified moment reads. The third is the original normalized
column 3, not a new approximating table. No coefficients or
nonvanishing are evaluated in this file. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
open NormalizedTable SmallProjectiveCubicCut ArchiveIntegerWedge
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Euler
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0Sparse (compactColumn actual_center_zero_compact_column)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def poleConst (n : ℤ) : Expr := .atom [n]

def poleScale (n : ℤ) (p : Segre.Col Expr) : Segre.Col Expr :=
  ⟨.coeff n p.a,.coeff n p.b,.coeff n p.c⟩

def poleAdd (p q : Segre.Col Expr) : Segre.Col Expr :=
  ⟨.plus p.a q.a,.plus p.b q.b,.plus p.c q.c⟩

def polePair (p : Segre.Col Expr) (t m l : Expr) : Segre.Col Expr :=
  ⟨.times t p.a,
    .plus (.times m p.a) (.times t p.b),
    .plus (.times l p.a) (.times t p.c)⟩

def poleTwo (a x y : Expr) : Segre.Col Expr :=
  ⟨.minus y (.times a x),x,.minus x (.coeff 3 y)⟩

def poleThree (a y z : Expr) : Segre.Col Expr :=
  ⟨.minus z (.times a y),y,.minus y (.coeff 4 z)⟩

def compactFirstPoleExpr : Segre.Col Expr :=
  let a:=momentX
  let y:=compactMomentExpr 4
  let z:=compactMomentExpr 5
  poleScale 2016 (polePair (poleThree a y z) a (poleConst (-1)) (poleConst (-1)))

def compactThirdPoleExpr : Segre.Col Expr :=
  let a:=momentX
  let x:=compactMomentExpr 3
  let y:=compactMomentExpr 4
  let z:=compactMomentExpr 5
  let a2:Expr:=.times a a
  let t3:Expr:=.minus (.plus (.coeff (-400) a2) (.coeff 220 a)) (poleConst 9)
  let m3:Expr:=.minus (.coeff 400 a) (poleConst 180)
  let l3:Expr:=.minus (.coeff 400 a) (poleConst 171)
  let t2:Expr:=.minus (.coeff 40 a2) (.coeff 11 a)
  let m2:Expr:=.minus (poleConst 9) (.coeff 40 a)
  let l2:Expr:=.minus (poleConst 9) (.coeff 38 a)
  poleScale 2016 (poleAdd (polePair (poleThree a y z) t3 m3 l3)
    (polePair (poleTwo a x y) t2 m2 l2))

def compactSExpr : Expr :=
  determinantExpr compactFirstPoleExpr compactThirdPoleExpr (compactColumn 3)

private theorem read_pole_const (x : R) (n : ℤ) : Packing.read x (poleConst n)=(n:R) := by
  simp [poleConst,Packing.read,IntegerPolyRootReplay.eval]

private theorem read_pole_scale (x : R) (n : ℤ) (p : Segre.Col Expr) :
    readColumn x (poleScale n p)=scale (n:R) (readColumn x p) := rfl

private theorem read_pole_add (x : R) (p q : Segre.Col Expr) :
    readColumn x (poleAdd p q)=add (readColumn x p) (readColumn x q) := rfl

private theorem read_pole_pair (x : R) (p : Segre.Col Expr) (t m l : Expr) :
    readColumn x (polePair p t m l)=projectedMomentPair (readColumn x p)
      (Packing.read x t) (Packing.read x m) (Packing.read x l) := rfl

private theorem read_pole_two (x : R) (a y z : Expr) :
    readColumn x (poleTwo a y z)=upperMomentTwo (Packing.read x a) (Packing.read x y) (Packing.read x z) := by
  simp only [poleTwo,upperMomentTwo,readColumn,Packing.read,Int.cast_ofNat]

private theorem read_pole_three (x : R) (a y z : Expr) :
    readColumn x (poleThree a y z)=upperMomentThree (Packing.read x a) (Packing.read x y) (Packing.read x z) := by
  simp only [poleThree,upperMomentThree,readColumn,Packing.read,Int.cast_ofNat]

private theorem read_compact_first_pole (x : R) :
    readColumn x compactFirstPoleExpr=compactCenterZeroB x
      (Packing.read x (compactMomentExpr 4)) (Packing.read x (compactMomentExpr 5)) := by
  simp only [compactFirstPoleExpr,compactCenterZeroB,read_pole_scale,read_pole_pair,read_pole_three,
    read_pole_const,read_momentX,Int.cast_ofNat,Int.cast_neg,Int.cast_one]

private theorem read_compact_third_pole (x : R) :
    readColumn x compactThirdPoleExpr=compactCenterZeroE x (Packing.read x (compactMomentExpr 3))
      (Packing.read x (compactMomentExpr 4)) (Packing.read x (compactMomentExpr 5)) := by
  simp only [compactThirdPoleExpr,compactCenterZeroE,read_pole_scale,read_pole_add,read_pole_pair,read_pole_two,
    read_pole_three,Packing.read,read_pole_const,read_momentX,Int.cast_ofNat,Int.cast_neg,pow_two]

/-- The packed scalar is exactly the oriented actual compact
three-pole determinant at any root, not merely a polynomial
which happens to have the same output at chosen residues. -/
theorem read_compact_center_zero_S (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    let q:=compactCenterZeroQ x (559:R) (archiveRawNormalizedR x (559:R) 0 2)
      (archiveRawNormalizedR x (559:R) 0 3)
    let m₀:=shiftedRightMoment q 3
    let m₁:=shiftedRightMoment q 4
    let m₂:=shiftedRightMoment q 5
    Packing.read x compactSExpr=
      Segre.det (compactCenterZeroB x m₁ m₂) (compactCenterZeroE x m₀ m₁ m₂)
        (normalized x (559:R) 0 3) := by
  change Segre.det (readColumn x compactFirstPoleExpr) (readColumn x compactThirdPoleExpr)
    (readColumn x (compactColumn 3))=_
  rw [read_compact_first_pole,read_compact_third_pole,actual_center_zero_compact_column,
    actual_center_zero_packed_moment f x root 3,actual_center_zero_packed_moment f x root 4,
    actual_center_zero_packed_moment f x root 5]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
