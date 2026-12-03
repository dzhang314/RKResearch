module

public import RKCert.ReviewedNative.SDIRK8BilateralFrame
public import RKCert.ReviewedNative.SDIRK8RegionalQuartetsC
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

/-- The only monomials in the two actual middle clocks after the means:
one bilinear term, with at most one clock repeated on a trilinear row. -/
structure Grid (V : Type*) where
  c00 : V
  c10 : V
  c01 : V
  c11 : V
  c20 : V
  c21 : V
  c02 : V
  c12 : V

def Grid.value {K : Type*} [CommRing K] (q : Grid ZP) (g x y : K) : K :=
  eval q.c00 g+x*eval q.c10 g+y*eval q.c01 g+x*y*eval q.c11 g+
    x^2*eval q.c20 g+x^2*y*eval q.c21 g+y^2*eval q.c02 g+x*y^2*eval q.c12 g

def cMean (p q : ZP) : ZP:=add (scale 2 p) (sub (0::q) q)
def cEarly (p q : ZP) : ZP:=sub (scale 2 p) (0::q)

def rowAC (a : Bi ZP) : Grid ZP:=
  ⟨cMean a.zz a.zx,cMean a.xz a.xx,scale 3 a.zx,scale 3 a.xx,[],[],[],[]⟩
def rowACD (t : Tri ZP) : Grid ZP:=
  let a:=rowAC t.z
  let b:=rowAC t.x
  ⟨a.c00,a.c10,add a.c01 b.c00,add a.c11 b.c10,[],[],b.c01,b.c11⟩
def rowABD (t : Tri ZP) : Grid ZP:=
  ⟨cEarly t.z.zz t.z.zx,add (cEarly t.z.xz t.z.xx) (scale 3 t.z.zx),
   cEarly t.x.zz t.x.zx,add (cEarly t.x.xz t.x.xx) (scale 3 t.x.zx),
   scale 3 t.z.xx,scale 3 t.x.xx,[],[]⟩

variable {K : Type*} [Field K] [CharZero K]

theorem eval_ac (a : Bi ZP) (g x y : K) : (rowAC a).value g x y=
    2*(onBi (fun p:ZP=>eval p g) a).eval ⟨x,1⟩ ⟨(3*y+g-1)/2,1⟩ := by
  simp only [Grid.value,rowAC,cMean,eval_add,eval_sub,eval_scale,eval,onBi,Bi.eval]
  push_cast
  ring

theorem eval_acd (a : Tri ZP) (g x y : K) : (rowACD a).value g x y=
    2*(onTri (fun p:ZP=>eval p g) a).eval ⟨x,1⟩ ⟨(3*y+g-1)/2,1⟩ ⟨y,1⟩ := by
  simp only [Grid.value,rowACD,rowAC,cMean,eval_add,eval_sub,eval_scale,eval,onTri,onBi,Tri.eval,Bi.eval]
  push_cast
  ring

theorem eval_abd (a : Tri ZP) (g x y : K) : (rowABD a).value g x y=
    2*(onTri (fun p:ZP=>eval p g) a).eval ⟨x,1⟩ ⟨(3*x-g)/2,1⟩ ⟨y,1⟩ := by
  simp only [Grid.value,rowABD,cEarly,eval_add,eval_sub,eval_scale,eval,onTri,onBi,Tri.eval,Bi.eval]
  push_cast
  ring

def raw0:=rowAC s2345.ac
def raw3:=rowACD s2345.acd
def raw4:=rowABD s2345.abd

/-- These three literal equations may be used at colliding head clocks
or when the coefficient of either surviving clock is zero. -/
theorem tensor_rows (g x y : K)
    (h : FiveCuts g 2 3 4 5 x ((3*x-g)/2) ((3*y+g-1)/2) y) :
    raw0.value g x y=0 ∧ raw3.value g x y=0 ∧ raw4.value g x y=0 := by
  have e:=eval_leaves g 2 3 4 5
  rw [material2345] at e
  have b : onBi (fun u:ZP=>eval u g) s2345.ac=matrixBi (bil g 2 4):=congrArg Sheet.ac e
  have c : onTri (fun u:ZP=>eval u g) s2345.acd=tensor3 (rightTri g 2 4 5):=congrArg Sheet.acd e
  have d : onTri (fun u:ZP=>eval u g) s2345.abd=tensor3 (leftTri g 2 3 5):=congrArg Sheet.abd e
  refine ⟨?_,?_,?_⟩
  · rw [raw0,eval_ac,b,← (bil_hom g 2 4).coefficients]
    exact mul_eq_zero_of_right _ (by simpa only [covariance,mask0_0,mask2_4,mask2_0,mask0_4,bil] using h.ac)
  · rw [raw3,eval_acd,c,(rightTri_hom g 2 4 5).tensor_eval]
    exact mul_eq_zero_of_right _ (by simpa only [covariance,mask0_0,mask2_45,mask2_0,mask0_45,rightTri] using h.acd)
  · rw [raw4,eval_abd,d,(leftTri_hom g 2 3 5).tensor_eval]
    exact mul_eq_zero_of_right _ (by simpa only [covariance,mask0_0,mask23_5,mask23_0,mask0_5,leftTri] using h.abd)

theorem regional_five (g x y : K) (nz : g≠0) (tall : L g≠0)
    (h : FiveCuts g 2 3 4 5 x ((3*x-g)/2) ((3*y+g-1)/2) y) :
    eval d9 g=0 ∨ eval d5 g=0 ∨ eval d7 g=0 ∨ eval d17 g=0 ∨ eval d28 g=0 := by
  rcases region2345 g nz tall (at2345 _ _ _ _ _ h) with z|z
  · exact Or.inl z
  · right
    change eval d5 g*(eval d7 g*(eval d17 g*eval d28 g))=0 at z
    simpa only [mul_eq_zero] using z

end RKResearch.Certified.Graded.IntegralWord.Bilateral
