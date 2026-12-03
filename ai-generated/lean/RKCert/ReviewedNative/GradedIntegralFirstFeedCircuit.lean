module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit

@[expose] public section
/-! The first of the two genuine projective sections, now paired with
an independent cubic in the physical first clock. -/
namespace RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing Circuit

def crossExpr (s : Sheet ZP) (j : Cubic ZP) : Expr :=
  let t:=onSheet Expr.atom s
  determinant (cub t.acd seed (ml t.ac seed) (ml t.ad seed)) (onCubic Expr.atom j)

variable {R : Type*} [CommRing R] (x : R)
private theorem seed_spec : onLine (Packing.read x) seed=base := by simp [seed,sz,so,Packing.read,eval,onLine,onPair,base,p0,p1]
private theorem mm_spec (f : Bi Expr) (p : Pair Expr) :
    onPair (Packing.read x) (mm f p)=(onBi (Packing.read x) f).move (onPair (Packing.read x) p) := by
  simp [onPair,onBi,mm,Bi.move,sz,Packing.read,eval]
private theorem ml_spec (f : Bi Expr) (p : Line Expr) :
    onLine (Packing.read x) (ml f p)=moveLine (onBi (Packing.read x) f) (onLine (Packing.read x) p) := by
  simp only [onLine,ml,moveLine,mm_spec]
private theorem bi_spec (f : Bi Expr) (p q : Pair Expr) :
    Packing.read x (bi f p q)=(onBi (Packing.read x) f).eval (onPair (Packing.read x) p) (onPair (Packing.read x) q) := rfl
private theorem tr_spec (f : Tri Expr) (p q r : Pair Expr) :
    Packing.read x (tr f p q r)=(onTri (Packing.read x) f).eval (onPair (Packing.read x) p) (onPair (Packing.read x) q) (onPair (Packing.read x) r) := by
  simp only [tr,Packing.read,bi_spec,Tri.eval,onTri,onPair]
private theorem cub_spec (f : Tri Expr) (a b c : Line Expr) :
    onCubic (Packing.read x) (cub f a b c)=cubic (onTri (Packing.read x) f).eval
      (onLine (Packing.read x) a) (onLine (Packing.read x) b) (onLine (Packing.read x) c) := by
  simp only [onCubic,cub,Packing.read,tr_spec,cubic,onLine]
private theorem determinant_spec (f h : Cubic Expr) :
    Packing.read x (determinant f h)=(bezout (onCubic (Packing.read x) f) (onCubic (Packing.read x) h)).det := by
  simp only [determinant,cr,Packing.read,bezout,onCubic,SymmetricThree.det,pow_two]
  ring

theorem cross_spec (a k l d : ℕ) (j : Cubic ZP) :
    Packing.read x (crossExpr (leaves a k l d) j)=
    (bezout (firstCubic x a l d) (onCubic (fun p=>eval p x) j)).det := by
  simp only [crossExpr,determinant_spec,cub_spec,ml_spec,seed_spec]
  have exactSheet:=eval_leaves x a k l d
  have ac:=congrArg Sheet.ac exactSheet
  have ad:=congrArg Sheet.ad exactSheet
  have tri:=congrArg Sheet.acd exactSheet
  change (bezout (cubic (onTri (fun p:ZP=>eval p x) (leaves a k l d).acd).eval
      base (moveLine (onBi (fun p:ZP=>eval p x) (leaves a k l d).ac) base)
      (moveLine (onBi (fun p:ZP=>eval p x) (leaves a k l d).ad) base))
    (onCubic (fun p:ZP=>eval p x) j)).det=_
  change onBi (fun p:ZP=>eval p x) (leaves a k l d).ac=matrixBi (bil x a l) at ac
  change onBi (fun p:ZP=>eval p x) (leaves a k l d).ad=matrixBi (bil x a d) at ad
  change onTri (fun p:ZP=>eval p x) (leaves a k l d).acd=tensor3 (rightTri x a l d) at tri
  rw [ac,ad,tri,(rightTri_hom x a l d).tensor_eval]
  rfl

end RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
