module

public import RKCert.ReviewedNative.ThreeBilinearSegre
public import RKCert.ReviewedNative.GradedIntegralCutCoordinates
public import RKCert.ReviewedNative.IntegerPolyPacking

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Sections
open SmallProjectiveCubicCut SmallProjectiveCubicCut.Segre IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def detE (x y z : Col ZP) : Expr:=
  let p (r s : ZP):=Expr.times (.atom r) (.atom s)
  let t (r s v w u : ZP):=Expr.times (.atom r) (.minus (p s v) (p w u))
  .plus (.minus (t x.a y.b z.c y.c z.b) (t y.a x.b z.c x.c z.b)) (t z.a x.b y.c x.c y.b)
def m0 (u v w : Bi ZP):=detE (get Bi.xz u v w) (get Bi.zx u v w) (get Bi.zz u v w)
def m1 (u v w : Bi ZP):=Expr.coeff (-1) (detE (get Bi.xx u v w) (get Bi.zx u v w) (get Bi.zz u v w))
def m2 (u v w : Bi ZP):=detE (get Bi.xx u v w) (get Bi.xz u v w) (get Bi.zz u v w)
def m3 (u v w : Bi ZP):=Expr.coeff (-1) (detE (get Bi.xx u v w) (get Bi.xz u v w) (get Bi.zx u v w))
def segreExpr (u v w : Bi ZP) : Expr:=.minus (.times (m0 u v w) (m3 u v w)) (.times (m1 u v w) (m2 u v w))

variable {R : Type*} [CommRing R]
theorem segre_spec (g : R) (u v w : Bi ZP) : Packing.read g (segreExpr u v w)=
    Segre.gate (onBi (fun p:ZP=>eval p g) u) (onBi (fun p:ZP=>eval p g) v) (onBi (fun p:ZP=>eval p g) w) := by
  simp only [segreExpr,m0,m1,m2,m3,detE,Packing.read,Segre.gate,minor0,minor1,minor2,minor3,det,Segre.get,onBi,
    Int.cast_neg,Int.cast_one,neg_one_mul]

end RKResearch.Certified.Graded.IntegralWord.Delayed.Sections
