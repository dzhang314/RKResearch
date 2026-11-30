module
public import SDIRKSevenAASpectral101Data
public import SDIRKSevenTowerVector
public import SDIRKSevenAAJetProgram
public import SDIRKSevenAAPrimaryCoeffProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (gOps gConst gShift fill residueOps)

/-- A shared, linear-length power cache, including the first power outside
it, for block Horner arithmetic in a monic residue quotient. -/
def powersWithNext {R : Type u} [Arithmetic R] (x a : R) : Nat→List R×R
  | 0 => ([],a)
  | n+1 => let q:=powersWithNext x (a*x) n; (a::q.1,q.2)

def dotPowers {R : Type u} [Arithmetic R] (f : Nat→R) : Nat→List R→R
  | _,[] => numR 0
  | j,b::bs=>f j*b+dotPowers f (j+1) bs

def groupHorner {R : Type u} [Arithmetic R] (f : Nat→R) (p : List R) (z : R) (w : Nat) : Nat→Nat→R
  | _,0 => numR 0
  | j,k+1 => dotPowers f j p+z*groupHorner f p z w (j+w) k

def blockedTape {R : Type u} [Arithmetic R] (rows : List (List Int)) (n k : Nat) (s _z : R)
    (cache : List R×R) : R :=
  groupHorner (fun j=>if j≤n then horner s (jetColumn rows j) else numR 0) cache.1 cache.2 10 0 k

def packetPoly {R : Type u} [Arithmetic R] (s : R) (a : List Nat) : R :=
  a.foldr (fun n t=>numR n+s*t) (numR 0)

def maskPoly {R : Type u} [Arithmetic R] (s : R) : R :=
  (s⇈40)*((s ⊖ numR 1)⇈6)*((s ⊖ numR 3)⇈10)*((s ⊖ numR 4)⇈5)

def Spectral101Entry.width (a : Spectral101Entry) : Nat := a.degree-1+1
abbrev Spectral101V (a : Spectral101Entry) := TowerVector.Vec Nat (a.degree-1)

@[implicit_reducible] def mod101Scalar : Arithmetic Nat := residueOps 101
local instance : Arithmetic Nat := mod101Scalar

def res101Vec (a : Spectral101Entry) (xs : List Nat) : Spectral101V a :=
  ⟨xs.take a.width,by change (xs.take a.width).length≤a.width; rw [List.length_take]; omega⟩

def res101Rel (a : Spectral101Entry) : Spectral101V a := res101Vec a a.low

@[implicit_reducible] def res101Ops (a : Spectral101Entry) : Arithmetic (Spectral101V a) :=
  gOps (·==0) (res101Rel a)

/-- Width-one quotients have a scalar root. It is the given relation,
not a truncated copy of [0,1]. -/
def res101S (a : Spectral101Entry) : Spectral101V a :=
  if h : a.width=1 then res101Rel a else
    ⟨[0,1],by
      have ha : 1≤a.width := by simp [Spectral101Entry.width]
      change 2≤a.width
      omega⟩

def res101Z (a : Spectral101Entry) : Spectral101V a := res101Vec a a.z

def res101InverseMask (a : Spectral101Entry) : Spectral101V a := res101Vec a a.maskInv

def res101InversePrefix (a : Spectral101Entry) : Spectral101V a := res101Vec a a.prefixInv

def res101Zero (a : Spectral101Entry) (x : Spectral101V a) : Bool := x.val.all (·==0)

def res101Poly {R : Type u} [Arithmetic R] (s : R) (a : Spectral101Entry) : R :=
  (s⇈a.width) ⊖ packetPoly s (a.low.take a.width)

def res101Prefix {R : Type u} [Arithmetic R] (s : R) (prev : List Spectral101Entry) : R :=
  prev.foldr (fun b t=>res101Poly s b*t) (numR 1)

def res101F (a : Spectral101Entry) : Spectral101V a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  let T:=powersWithNext (res101Z a) (numR 1) 10
  blockedTape primaryFCoeffs 30 4 (res101S a) (res101Z a) T

def res101H (a : Spectral101Entry) : Spectral101V a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  let T:=powersWithNext (res101Z a) (numR 1) 10
  blockedTape secondaryHCoeffs 92 10 (res101S a) (res101Z a) T

def res101EqualOne (a : Spectral101Entry) (x : Spectral101V a) : Bool :=
  fill x == fill (gConst 1 : Spectral101V a)

def res101UnitChecks (prev : List Spectral101Entry) (a : Spectral101Entry) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  let s:=res101S a
  res101EqualOne a (maskPoly s*res101InverseMask a) &&
    res101EqualOne a (res101Prefix s prev*res101InversePrefix a)

def res101OnePass (prev : List Spectral101Entry) (a : Spectral101Entry) : Bool :=
  (res101Zero a (res101F a) && res101Zero a (res101H a)) && res101UnitChecks prev a

def res101Run (prev : List Spectral101Entry) : List Spectral101Entry→Bool
  | []=>true
  | a::tail=>res101OnePass prev a && res101Run (prev++[a]) tail

def res101Group0 : List Spectral101Entry := spectral101Entries.take 14
def res101Group1 : List Spectral101Entry := (spectral101Entries.drop 14).take 2
def res101Group2 : List Spectral101Entry := spectral101Entries.drop 16

def res101Passed0 : Bool := res101Run [] res101Group0
def res101Passed1 : Bool := res101Run res101Group0 res101Group1
def res101Passed2 : Bool := res101Run (res101Group0++res101Group1) res101Group2

def res101PolyList (a : Spectral101Entry) : List Nat :=
  ((a.low.take a.width).map (fun c=>fromInt 101 (-Int.ofNat c)))++[1]

def res101AllCoeffs : List Nat := spectral101Entries.foldr (fun a w=>
  coeffProduct (res101PolyList a) w) [1]

def res101ListPassed : Bool := res101AllCoeffs==spectral101Monic

end RKResearch.Certified.MixedResidue.AAFour
end
