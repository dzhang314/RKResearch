module

public import RKCert.ReviewedNative.GradedIntegralBasisPolys
public import RKCert.ReviewedNative.GradedIntegralCutProjection

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut IntegerPolyRootReplay

structure Tri (V : Type*) where
  z : Bi V
  x : Bi V

structure Sheet (V : Type*) where
  ac : Bi V
  ad : Bi V
  bd : Bi V
  acd : Tri V
  abd : Tri V

def onPair {U V : Type*} (h : U→V) (p : Pair U) : Pair V := ⟨h p.x,h p.z⟩
def onLine {U V : Type*} (h : U→V) (p : Line U) : Line V := ⟨onPair h p.zero,onPair h p.slope⟩
def onBi {U V : Type*} (h : U→V) (p : Bi U) : Bi V := ⟨h p.zz,h p.xz,h p.zx,h p.xx⟩
def onTri {U V : Type*} (h : U→V) (p : Tri U) : Tri V := ⟨onBi h p.z,onBi h p.x⟩
def onCubic {U V : Type*} (h : U→V) (p : Cubic U) : Cubic V := ⟨h p.a,h p.b,h p.c,h p.d⟩
def onSheet {U V : Type*} (h : U→V) (p : Sheet U) : Sheet V :=
  ⟨onBi h p.ac,onBi h p.ad,onBi h p.bd,onTri h p.acd,onTri h p.abd⟩

def collectBi {V : Type*} (f : Bool→Bool→V) : Bi V := ⟨f false false,f true false,f false true,f true true⟩
def collectTri {V : Type*} (f : Bool→Bool→Bool→V) : Tri V :=
  ⟨collectBi (fun p q=>f p q false),collectBi (fun p q=>f p q true)⟩

def leaves (a k l d : ℕ) : Sheet ZP :=
  ⟨collectBi (coBi a l),collectBi (coBi a d),collectBi (coBi k d),
    collectTri (coRm a l d),collectTri (coLm a k d)⟩

variable {R : Type*} [CommRing R]

def Tri.eval (t : Tri R) (p q u : Pair R) := u.z*t.z.eval p q+u.x*t.x.eval p q
def tensor3 (F : Pair R→Pair R→Pair R→R) : Tri R :=
  ⟨matrixBi (fun p q=>F p q p0),matrixBi (fun p q=>F p q p1)⟩

theorem ThreeHom.freezeLast {F : Pair R→Pair R→Pair R→R} (h : ThreeHom F) (u : Pair R) :
    TwoHom (fun p q=>F p q u) := ⟨fun q=>h.left q u,fun p=>h.center p u⟩

theorem ThreeHom.tensor_eval {F : Pair R→Pair R→Pair R→R} (h : ThreeHom F) :
    (tensor3 F).eval=F := by
  funext p q u
  have z := (h.freezeLast p0).coefficients p q
  have x := (h.freezeLast p1).coefficients p q
  exact (congrArg₂ (fun v w=>u.z*v+u.x*w) z.symm x.symm).trans (h.right p q u).symm

def actualSheet (g : R) (a k l d : ℕ) : Sheet R :=
  ⟨matrixBi (bil g a l),matrixBi (bil g a d),matrixBi (bil g k d),
    tensor3 (rightTri g a l d),tensor3 (leftTri g a k d)⟩

theorem eval_leaves (g : R) (a k l d : ℕ) :
    onSheet (fun u:ZP=>eval u g) (leaves a k l d)=actualSheet g a k l d := by
  simp only [onSheet,leaves,onTri,onBi,collectTri,collectBi,actualSheet,
    eval_coBi,eval_coRm,eval_coLm]
  rfl

def carrier (t : Sheet R) : R :=
  let d:=moveLine t.ad base
  (bezout (cubic t.acd.eval base (moveLine t.ac base) d)
    (cubic t.abd.eval base (moveLine t.bd.flip d) d)).det

theorem carrier_actual (g : R) (a k l d : ℕ) :
    carrier (actualSheet g a k l d)=projection g a k l d := by
  simp only [carrier,actualSheet,(rightTri_hom g a l d).tensor_eval,(leftTri_hom g a k d).tensor_eval]
  rfl

end RKResearch.Certified.Graded.IntegralWord
