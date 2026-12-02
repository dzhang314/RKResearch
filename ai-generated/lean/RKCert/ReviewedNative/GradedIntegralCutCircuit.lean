module

public import RKCert.ReviewedNative.GradedIntegralCutCoordinates
public import RKCert.ReviewedNative.IntegerPackedExprEquality

@[expose] public section
/-! A division-free circuit in the 28 integral tensor coefficients.
Its scalar interpretation is the actual undivided clock determinant,
including at rank drops. -/
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing
namespace Circuit

def sz : Expr := .atom []
def so : Expr := .atom [1]
def seed : Line Expr := ⟨⟨sz,so⟩,⟨so,sz⟩⟩

def mm (f : Bi Expr) (p : Pair Expr) : Pair Expr :=
  ⟨Expr.minus sz (Expr.plus (Expr.times f.xz p.x) (Expr.times f.zz p.z)),Expr.plus (Expr.times f.xx p.x) (Expr.times f.zx p.z)⟩
def ml (f : Bi Expr) (p : Line Expr) : Line Expr := ⟨mm f p.zero,mm f p.slope⟩
def flip (f : Bi Expr) : Bi Expr := ⟨f.zz,f.zx,f.xz,f.xx⟩
def bi (f : Bi Expr) (p q : Pair Expr) : Expr :=
  Expr.plus (Expr.plus (Expr.plus (Expr.times (Expr.times f.zz p.z) q.z) (Expr.times (Expr.times f.xz p.x) q.z))
    (Expr.times (Expr.times f.zx p.z) q.x)) (Expr.times (Expr.times f.xx p.x) q.x)
def tr (f : Tri Expr) (p q r : Pair Expr) :=
  Expr.plus (Expr.times r.z (bi f.z p q)) (Expr.times r.x (bi f.x p q))
def cub (f : Tri Expr) (a b c : Line Expr) : Cubic Expr :=
  ⟨tr f a.zero b.zero c.zero,
    Expr.plus (Expr.plus (tr f a.slope b.zero c.zero) (tr f a.zero b.slope c.zero)) (tr f a.zero b.zero c.slope),
    Expr.plus (Expr.plus (tr f a.slope b.slope c.zero) (tr f a.slope b.zero c.slope)) (tr f a.zero b.slope c.slope),
    tr f a.slope b.slope c.slope⟩
def cr (f h g k : Expr) : Expr := Expr.minus (Expr.times f h) (Expr.times g k)
def determinant (p q : Cubic Expr) : Expr :=
  let a:=cr p.b q.a q.b p.a
  let b:=cr p.c q.a q.c p.a
  let c:=cr p.d q.a q.d p.a
  let d:=Expr.plus c (cr p.c q.b q.c p.b)
  let e:=cr p.d q.b q.d p.b
  let f:=cr p.d q.c q.d p.c
  Expr.plus (Expr.minus (Expr.times a (cr d f e e)) (Expr.times b (cr b f c e))) (Expr.times c (cr b e c d))
def run (s : Sheet Expr) : Expr :=
  let d:=ml s.ad seed
  determinant (cub s.acd seed (ml s.ac seed) d) (cub s.abd seed (ml (flip s.bd) d) d)
def encoded (s : Sheet ZP) := run (onSheet Expr.atom s)

variable {R : Type*} [CommRing R] (x : R)
private theorem seed_spec : onLine (Packing.read x) seed=base := by simp [seed,sz,so,Packing.read,eval,onLine,onPair,base,p0,p1]
private theorem mm_spec (f : Bi Expr) (p : Pair Expr) :
    onPair (Packing.read x) (mm f p)=(onBi (Packing.read x) f).move (onPair (Packing.read x) p) := by
  simp [onPair,onBi,mm,Bi.move,sz,Packing.read,eval]
private theorem ml_spec (f : Bi Expr) (p : Line Expr) :
    onLine (Packing.read x) (ml f p)=moveLine (onBi (Packing.read x) f) (onLine (Packing.read x) p) := by
  simp only [onLine,ml,moveLine,mm_spec]
private theorem flip_spec (f : Bi Expr) :
    onBi (Packing.read x) (flip f)=(onBi (Packing.read x) f).flip := rfl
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
theorem run_spec (s : Sheet Expr) :
    Packing.read x (run s)=carrier (onSheet (Packing.read x) s) := by
  simp only [run,determinant_spec,cub_spec,ml_spec,seed_spec,flip_spec,carrier,onSheet]

theorem encoded_spec (a k l d : ℕ) :
    Packing.read x (encoded (leaves a k l d))=projection x a k l d := by
  rw [encoded,run_spec]
  change carrier (onSheet (fun v:ZP=>eval v x) (leaves a k l d))=_
  rw [eval_leaves,carrier_actual]

end Circuit
end RKResearch.Certified.Graded.IntegralWord
