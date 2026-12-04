module

public import RKCert.ReviewedNative.IntegerKroneckerTransfer
public import RKCert.ReviewedNative.SDIRK8RegularBilinearRows
import Mathlib.Tactic.Ring

@[expose] public section

/-! The coefficients in the two shift variables are ordinary minors before
any clock is substituted. Keeping these minors instead of subtracting
four evaluations also avoids artificial coefficient growth. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker SmallProjectiveCubicCut
open GradedPathHeight.MiddlePencil

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def negC (x : Circuit) := Circuit.atom [] ⊟ x

def minorC (m : NineCells Circuit) (i j : Fin 3) :=
  m 0 0 ⊠ m i j ⊟ m 0 j ⊠ m i 0

def polarC (m n : NineCells Circuit) (i j : Fin 3) :=
  m 0 0 ⊠ n i j ⊞ n 0 0 ⊠ m i j ⊟ m 0 j ⊠ n i 0 ⊟ n 0 j ⊠ m i 0

def fourC (f : Fin 3 → Fin 3 → Circuit) : Bi Circuit :=
  ⟨f 1 1,negC (f 1 2),negC (f 2 1),f 2 2⟩

def detC (a b c : Segre.Col Circuit) :=
  a.a ⊠ (b.b ⊠ c.c ⊟ b.c ⊠ c.b) ⊟
    b.a ⊠ (a.b ⊠ c.c ⊟ a.c ⊠ c.b) ⊞ c.a ⊠ (a.b ⊠ b.c ⊟ a.c ⊠ b.b)

def gateC (p q r : Bi Circuit) :=
  let a:=Segre.get Bi.xx p q r
  let b:=Segre.get Bi.xz p q r
  let c:=Segre.get Bi.zx p q r
  let d:=Segre.get Bi.zz p q r
  detC b c d ⊠ negC (detC a b c) ⊟ negC (detC a c d) ⊠ detC a b d

def biValue {R : Type*} [CommRing R] (x y : R) (b : Bi Circuit) : Bi R :=
  ⟨value x y b.zz,value x y b.xz,value x y b.zx,value x y b.xx⟩

theorem four_minor {R : Type*} [CommRing R] (x y : R) (m : NineCells Circuit) :
    biValue x y (fourC (minorC m))=strictForm (fun i j=>value x y (m i j)) := by
  simp only [biValue,fourC,minorC,negC,strictForm,corners,shifted,detTwo,value,IntegerPolyRootReplay.eval]
  congr 1 <;> ring

theorem four_polar {R : Type*} [CommRing R] (x y : R) (m n : NineCells Circuit) :
    biValue x y (fourC (polarC m n))=mixedForm (fun i j=>value x y (m i j)) (fun i j=>value x y (n i j)) := by
  simp only [biValue,fourC,polarC,negC,mixedForm,corners,shifted,polar,value,IntegerPolyRootReplay.eval]
  congr 1 <;> ring

theorem evaluate_gate {R : Type*} [CommRing R] (x y : R) (p q r : Bi Circuit) :
    value x y (gateC p q r)=Segre.gate (biValue x y p) (biValue x y q) (biValue x y r) := by
  simp only [gateC,detC,negC,value,IntegerPolyRootReplay.eval,zero_sub,Segre.gate,
    Segre.minor0,Segre.minor1,Segre.minor2,Segre.minor3,Segre.det,Segre.get,biValue]

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
