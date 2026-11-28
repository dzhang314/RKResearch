module

public import Init

@[expose] public section

namespace RKCert.ERK10NonOriginCubicScalars

def sumN (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun z i => z + f i) 0

-- Ascending Y and c coefficients of Y(Y-1)(Y-c) and the terminal cubic.
def B : Array (Array Int) := #[#[],#[0,1],#[-1,-1],#[1]]
def V : Array (Array Int) :=
  #[#[-5,45,-108,75],#[30,-291,732,-525],#[-54,549,-1428,1050],#[30,-315,840,-630]]

def vcoeff (Y c : Nat) : Int := (V.getD Y #[]).getD c 0
def bcoeff (Y c : Nat) : Int := (B.getD Y #[]).getD c 0

-- 2520 is divisible by every integration denominator appearing here.
def mcoeff (j k : Nat) : Int :=
  sumN 4 fun i => sumN 4 fun l =>
    (2520 / Int.ofNat (i+l+j+1)) *
      sumN (k+1) (fun a => bcoeff i a * vcoeff l (k-a))

def target (j k : Nat) : Int :=
  if j=0 then (#[6,-84,504,-1008,630] : Array Int).getD k 0
  else if j=k then 3 else 0

def momentReceipt : Bool :=
  (List.range 4).all fun j =>
    (List.range 5).all fun k => decide (mcoeff j k = target j k)

def projectiveRootless (p : Nat) (c : Array Int) : Bool :=
  decide (c.getD 3 0 % Int.ofNat p ≠ 0) &&
   (List.range p).all fun z =>
     decide (sumN 4 (fun j => c.getD j 0 * (Int.ofNat z)^j) % Int.ofNat p ≠ 0)

theorem terminal_moments : momentReceipt = true := by decide +kernel
theorem center_cubic_rootless :
    projectiveRootless 13 #[362024293632,-4342746664868,-32692496039640,107600091571325] = true :=
  by decide +kernel
theorem second_slice_cubic_rootless :
    projectiveRootless 37 #[-376938696196617984,345733100423170200,215870951327308965819,76417784014374430670] = true :=
  by decide +kernel
theorem unscaled_paid_second_slice :
    projectiveRootless 37 #[22,18,27,19] = true := by decide +kernel

#print axioms RKCert.ERK10NonOriginCubicScalars.terminal_moments
#print axioms RKCert.ERK10NonOriginCubicScalars.center_cubic_rootless
#print axioms RKCert.ERK10NonOriginCubicScalars.second_slice_cubic_rootless
#print axioms RKCert.ERK10NonOriginCubicScalars.unscaled_paid_second_slice
end RKCert.ERK10NonOriginCubicScalars
