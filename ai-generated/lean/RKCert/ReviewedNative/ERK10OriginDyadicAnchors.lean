module

public import RKCert.ReviewedNative.ERK10OriginTwoAdic

@[expose] public section

namespace RKCert.ERK10OriginDyadicAnchors
open RKCert.ERK10OriginTwoAdic (sumN choose uniformCheck)
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def minors : Array (Array (Array Int)) := #[#[#[0,0,-60],#[0,60,1410],#[5,-1725,-12576],#[40,16692,56136],#[-534,-78396,-137418],#[1314,201984,185388],#[-900,-289590,-127260],#[0,214200,34020],#[0,-63000,0]],#[#[0,0,360],#[0,-360,-8712],#[-30,10560,80160],#[-198,-105108,-367872],#[2994,507180,922530],#[-7566,-1337952,-1271676],#[5250,1957620,890820],#[0,-1474200,-243180],#[0,441000,0]],#[#[0,0,-648],#[0,648,15984],#[54,-19260,-150048],#[306,195228,701316],#[-5118,-958860,-1788108],#[13188,2570064,2503284],#[-9240,-3814440,-1780380],#[0,2910600,493920],#[0,-882000,0]],#[#[0,0,360],#[0,-360,-9000],#[-30,10800,85680],#[-150,-110880,-405720],#[2730,551460,1047060],#[-7140,-1495200,-1483020],#[5040,2242800,1067220],#[0,-1728720,-299880],#[0,529200,0]]]

def a (j i l : Nat) : Int := ((minors.getD j #[]).getD i #[]).getD l 0

/-- The actual coefficient of Z^j t^k u^l after the three translations.
In the reciprocal f chart, reverse its homogeneous quadratic coefficients. -/
def coefficient (c dc f df : Int) (rec : Bool) (y dy : Int) (j k l : Nat) : Int :=
  dy^j * dc^k * df^l *
    sumN (4-j) (fun q =>
      ((choose (q+j) j : Nat):Int)*y^q *
      sumN (9-k) (fun i =>
        ((choose (i+k) k : Nat):Int)*c^i *
        sumN (3-l) (fun s =>
          ((choose (s+l) l : Nat):Int)*f^s *
            a (q+j) (i+k) (if rec then 2-(s+l) else s+l))))

/-- Certifies exact coefficient divisibility, then the four pointwise
parity masks of the primitive four-component polynomial. -/
def check (c dc f df : Int) (rec : Bool) (y dy : Int) (e : Nat)
    (ms : Array Int) : Bool :=
  let scale : Int := 2^e
  let data := (List.range 4).map fun j =>
    (List.range 9).map fun k =>
      (List.range 3).map fun l => coefficient c dc f df rec y dy j k l
  data.all (fun r => r.all (fun s => s.all fun n => decide (n%scale=0))) &&
    (List.range 4).all fun i =>
      decide (
        sumN 4 (fun j => (2:Int)^j *
          ((sumN 9 (fun k => (Int.ofNat (i/2))^k *
            sumN 3 (fun l => (Int.ofNat (i%2))^l *
              ((((data[j]?.getD [])[k]?.getD [])[l]?.getD 0)/scale))))%2))
          = ms.getD i 0)

theorem odd_anchor_no_pole_root_receipt : uniformCheck 1 2 true 4 3 = true :=
  by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.odd_anchor_no_pole_root_receipt

theorem box00 : check 8 16 0 2 true 0 1 2 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box00
theorem box01 : check 8 16 1 2 false 0 1 2 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box01
theorem box02 : check 8 16 2 4 false 0 1 4 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box02
theorem box03 : check 8 16 0 8 false 0 1 6 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box03
theorem box04 : check 8 64 4 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box04
theorem box05 : check 8 64 12 32 false 0 1 10 #[14,14,14,14] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box05
theorem box06 : check 8 64 20 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box06
theorem box07 : check 8 64 28 32 false 0 1 10 #[15,15,15,15] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box07
theorem box08 : check 24 64 4 32 false 0 1 10 #[15,15,15,15] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box08
theorem box09 : check 24 64 12 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box09
theorem box10 : check 24 64 20 32 false 0 1 10 #[14,14,14,14] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box10
theorem box11 : check 24 64 28 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box11
theorem box12 : check 40 64 4 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box12
theorem box13 : check 40 64 12 32 false 0 1 10 #[15,15,15,15] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box13
theorem box14 : check 40 64 20 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box14
theorem box15 : check 40 64 28 32 false 0 1 10 #[14,14,14,14] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box15
theorem box16 : check 56 64 4 32 false 0 1 10 #[14,14,14,14] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box16
theorem box17 : check 56 64 12 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box17
theorem box18 : check 56 64 20 32 false 0 1 10 #[15,15,15,15] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box18
theorem box19 : check 56 64 28 32 false 0 1 8 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box19
theorem box20 : check 8 64 28 32 false 1 2 11 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box20
theorem box21 : check 24 64 4 32 false 1 2 12 #[2,2,3,3] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box21
theorem box22 : check 40 64 12 32 false 1 2 12 #[2,2,3,3] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box22
theorem box23 : check 56 64 20 32 false 1 2 11 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box23
theorem box24 : check 1 2 0 2 false 0 1 0 #[1,1,1,1] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box24
theorem box25 : check 1 2 0 2 true 0 1 1 #[2,3,2,3] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box25
theorem box26 : check 1 2 1 4 false 0 1 1 #[13,13,13,13] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box26
theorem box27 : check 1 2 3 4 false 0 1 1 #[12,12,12,12] = true := by decide +kernel
#print axioms RKCert.ERK10OriginDyadicAnchors.box27

end RKCert.ERK10OriginDyadicAnchors
