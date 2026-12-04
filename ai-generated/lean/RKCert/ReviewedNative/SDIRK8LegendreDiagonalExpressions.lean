module

public import RKCert.ReviewedNative.IntegerKroneckerDiagonalGrid
public import RKCert.ReviewedNative.SDIRK8LegendreCofactorPencil

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
open IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid SmallProjectiveCubicCut

abbrev F := Formula
local infixl:65 " ⊞ " => Formula.add
local infixl:65 " ⊟ " => Formula.sub
local infixl:70 " ⊠ " => Formula.mul

def lit (z : ℤ) : F := .atom [z]
def diagonal : F := .atom [0,1]
def powF (x : F) : ℕ→F
  | 0=>lit 1
  | n+1=>powF x n ⊠ x

def betaF (rVar : F) := lit 1 ⊞ lit 2 ⊠ rVar ⊟ powF rVar 2
def feedF (rVar : F) := lit 4 ⊠ rVar ⊟ betaF rVar ⊠ (lit 2 ⊟ rVar)
def cubicF (rVar : F) := lit 4 ⊠ powF rVar 3 ⊟ lit 12 ⊠ powF rVar 2 ⊞ lit 3 ⊠ rVar ⊞ lit 2
def numeratorF (rVar : F) := (lit 0 ⊟ betaF rVar) ⊠ cubicF rVar
def commonF (rVar : F) := feedF rVar ⊠ betaF rVar ⊠ numeratorF rVar
def massF (g rVar : F) := lit 2 ⊠ powF (g ⊠ rVar) 2 ⊠ commonF rVar
def gaussF (x : F) := lit 1 ⊟ lit 20 ⊠ x ⊞ lit 90 ⊠ powF x 2 ⊟ lit 140 ⊠ powF x 3 ⊞ lit 70 ⊠ powF x 4

def ranges (g rVar : F) : Fin 3→F := ![g,g ⊞ g ⊠ rVar,g ⊞ lit 2 ⊠ (g ⊠ rVar)]
def weightsF (rVar : F) : Fin 3→F := ![commonF rVar,feedF rVar ⊠ numeratorF rVar,powF (feedF rVar) 2 ⊠ betaF rVar]
def samplesF (g rVar : F) (i : Fin 3) := weightsF rVar i ⊠ gaussF (ranges g rVar i)
def defectsF (rVar : F) : Fin 3→F :=
  ![commonF rVar,commonF rVar ⊠ betaF rVar,betaF rVar ⊠ powF (numeratorF rVar) 2]

def quadF (rev : Bool) (g h : F) (rVar : Fin 3→F) : Fin 3→F :=
  let a:=if rev then lit 1 ⊟ g else lit 0 ⊟ g
  let b:=if rev then lit (-1) else lit 1
  let q:=lit 4 ⊠ rVar 1 ⊟ lit 3 ⊠ rVar 0 ⊟ rVar 2
  let r:=rVar 2 ⊟ lit 2 ⊠ rVar 1 ⊞ rVar 0
  ![lit 2 ⊠ rVar 0 ⊠ powF h 2 ⊞ q ⊠ h ⊠ a ⊞ r ⊠ powF a 2,q ⊠ h ⊠ b ⊞ lit 2 ⊠ r ⊠ a ⊠ b,r ⊠ powF b 2]

def pF (rev : Bool) (g rVar : F) := quadF rev g (g ⊠ rVar) (samplesF g rVar)
def dF (rev : Bool) (g rVar : F) := quadF rev g (g ⊠ rVar) (defectsF rVar)
def rowF (g lVar rVar : F) (i : Fin 3) : Bi F :=
  ⟨pF true g rVar i,lit 0 ⊟ pF false g lVar i,dF false g lVar i,lit 0 ⊟ dF true g rVar i⟩

def detF (a b c : Segre.Col F) :=
  a.a ⊠ (b.b ⊠ c.c ⊟ b.c ⊠ c.b) ⊟ b.a ⊠ (a.b ⊠ c.c ⊟ a.c ⊠ c.b) ⊞ c.a ⊠ (a.b ⊠ b.c ⊟ a.c ⊠ b.b)

def rawRows (f r : F) (row : Fin 3→Bi F) : F :=
  let a:=Segre.get Bi.xx (row 0) (row 1) (row 2)
  let b:=Segre.get Bi.xz (row 0) (row 1) (row 2)
  let c:=Segre.get Bi.zx (row 0) (row 1) (row 2)
  let d:=Segre.get Bi.zz (row 0) (row 1) (row 2)
  powF r 2 ⊠ detF b c d ⊠ (lit 0 ⊟ detF a b c) ⊟ powF f 2 ⊠ (lit 0 ⊟ detF a c d) ⊠ detF a b d

def cofactorF (g lVar rVar : F) := rawRows (massF g lVar) (massF g rVar) (rowF g lVar rVar)

def guardF (rVar : F) := powF rVar 8 ⊠ powF (betaF rVar) 6 ⊠ powF (feedF rVar) 2 ⊠ powF (cubicF rVar) 2
def factorF (g lVar rVar : F) := lit 1024 ⊠ powF g 6 ⊠ (lVar ⊟ rVar) ⊠ guardF lVar ⊠ guardF rVar

def nested (x : F) : List F→F
  | []=>lit 0
  | a::t=>a ⊞ x ⊠ nested x t
def tensorF (lVar rVar : F) (cs : List (List ZP)) :=
  nested (lVar ⊠ rVar) (cs.map (fun p=>nested (lVar ⊞ rVar) (p.map Formula.atom)))

def left := cofactorF diagonal .u .v
def right (cs : List (List ZP)) := factorF diagonal .u .v ⊠ tensorF .u .v cs

end RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
