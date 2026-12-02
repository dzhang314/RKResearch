module

public import RKCert.ReviewedNative.IndexedBilinearReceipts

@[expose] public section

/-! All finite roles of the order-nine, cutoff-four forward/dual bank.
Roles are evaluated on the original fourteen coordinates: thirteen stage
entries and a separate affine scalar. The left and right pullbacks are
different, even on the same low and high generators. -/
namespace RKResearch.Certified.SDIRK9Graded

open IndexedBilinearReceipts

def loCount : Nat → Nat
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 0

def hiCount : Nat → Nat
  | 5 => 9 | 6 => 6 | 7 => 4 | 8 => 2 | 9 => 1 | _ => 0

def first (h : Nat) : Bool := h==1 || h==3 || h==6 || h==8 || h==10

structure Symbols where
  nullIdx : Nat
  unitIdx : Nat
  gamma : Nat
  A : Nat → Nat → Nat
  w : Nat → Nat
  prod : Nat → Nat
  sum : Nat → Nat
  low : Nat → Nat → Nat → Nat
  high : Nat → Nat → Nat → Nat
  lowCoord : Nat → Nat → Nat → Nat
  highCoord : Nat → Nat → Nat → Nat
  boundaryVec : Nat → Nat → Nat → Nat
  acted : Nat → Nat → Nat → Nat
  adj : Nat → Nat → Nat → Nat
  mixed : Bool → Nat → Nat → Nat → Nat
  added : Bool → Nat → Nat → Nat → Nat

def Symbols.operand (D : Symbols) (v : Bool) (n a h : Nat) : Nat :=
  if v && h != 13 then D.acted n a h else D.low n a h

def Symbols.mulEntry (D : Symbols) (v : Bool) (n a row col : Nat) : Nat :=
  if row=col then if 0<row && first (row-1) then D.added v n a (row-1) else D.operand v n a row
  else if row=col+1 && first col then D.operand v n a row
  else if col=row+1 && first row then D.mixed v n a row
  else D.nullIdx

def priorJoins (n i : Nat) : Nat := ((List.range i).map fun k => loCount k*loCount (n-k)).sum

def joinNumber (i j a b : Nat) := priorJoins (i+j) i+a*loCount j+b

def priorDual (n k : Nat) : Nat := ((List.range k).map fun j => 2*loCount j*hiCount (n+j)).sum

def dualNumber (n k a t : Nat) (left : Bool) : Nat :=
  1+priorDual n k+2*(a*hiCount (n+k)+t)+(if left then 1 else 0)

inductive Role where
  | forward (n a h : Nat)
  | pairMix (v : Bool) (n a h : Nat)
  | pairSum (v : Bool) (n a h : Nat)
  | smallOut (n a : Nat)
  | smallJoin (i j a b h : Nat)
  | midVec (i j a b h : Nat)
  | midRow (i j a b t : Nat)
  | dualSrc (n h : Nat)
  | adjoint (n k a t h : Nat)
  | dualJoin (n k a t : Nat) (left : Bool) (h : Nat)
deriving DecidableEq

/-- Every summand of a dense coordinate expression is preserved, even if a
stage-matrix entry is the zero symbol. -/
def dotTerms (m : Nat) (c : ℤ) (x y : Nat → Nat) : List Monomial :=
  (List.range m).map fun k => ⟨c,x k,y k⟩

def Role.terms (D : Symbols) : Role → List Monomial
  | .forward n a h =>
    dotTerms 13 n (D.A h) (D.low n a) ++ [⟨-1,D.acted n a h,D.unitIdx⟩]
  | .pairMix v n a h =>
    [⟨-1,D.prod h,D.operand v n a (h+1)⟩,⟨-1,D.mixed v n a h,D.unitIdx⟩]
  | .pairSum v n a h =>
    [⟨1,D.operand v n a h,D.unitIdx⟩,⟨1,D.sum h,D.operand v n a (h+1)⟩,⟨-1,D.added v n a h,D.unitIdx⟩]
  | .smallOut n a =>
    dotTerms 13 n D.w (D.low n a) ++ [⟨-1,D.low n a 13,D.unitIdx⟩]
  | .smallJoin i j a b h =>
    dotTerms 14 1 (D.mulEntry true j b h) (D.low i a) ++
    dotTerms (loCount (i+j)) (-1) (D.lowCoord (i+j) (joinNumber i j a b)) (fun k => D.low (i+j) k h)
  | .midVec i j a b h =>
    dotTerms 14 1 (D.mulEntry true j b h) (D.low i a) ++
      [⟨-1,D.boundaryVec (i+j) (joinNumber i j a b) h,D.unitIdx⟩]
  | .midRow i j a b t =>
    dotTerms 14 1 (D.boundaryVec (i+j) (joinNumber i j a b)) (D.high (i+j) t)
  | .dualSrc n h =>
    (if h<13 then [⟨(n : ℤ),D.w h,D.unitIdx⟩] else [⟨-1,D.unitIdx,D.unitIdx⟩]) ++
    dotTerms (hiCount n) (-1) (D.highCoord n 0) (fun k => D.high n k h)
  | .adjoint n k a t h =>
    dotTerms 14 1 (D.high (n+k) t) (fun j => D.mulEntry false k a j h) ++
      [⟨-1,D.adj n (dualNumber n k a t true) h,D.unitIdx⟩]
  | .dualJoin n k a t left h =>
    (if left && h<13 then dotTerms 13 n (D.adj n (dualNumber n k a t true)) (fun j => D.A j h)
     else dotTerms 14 1 (D.high (n+k) t) (fun j => D.mulEntry (!left) k a j h)) ++
      dotTerms (hiCount n) (-1) (D.highCoord n (dualNumber n k a t left)) (fun l => D.high n l h)

/-- A small natural lookup key. Bounds matter only when enumerating legal
roles; outside the bank no property of this key is required. -/
def Role.key : Role → Nat × Nat × Nat
  | .forward n a h => (0,n,13*a+h)
  | .pairMix v n a h => (if v then 2 else 1,n,14*a+h)
  | .pairSum v n a h => (if v then 4 else 3,n,14*a+h)
  | .smallOut n a => (5,n,a)
  | .smallJoin i j a b h => (6,i+j,14*joinNumber i j a b+h)
  | .midVec i j a b h => (7,i+j,14*joinNumber i j a b+h)
  | .midRow i j a b t => (8,i+j,hiCount (i+j)*joinNumber i j a b+t)
  | .dualSrc n h => (9,n,h)
  | .adjoint n k a t h => (10,n,13*dualNumber n k a t true+h)
  | .dualJoin n k a t left h => (11,n,14*dualNumber n k a t left+h)

end RKResearch.Certified.SDIRK9Graded
