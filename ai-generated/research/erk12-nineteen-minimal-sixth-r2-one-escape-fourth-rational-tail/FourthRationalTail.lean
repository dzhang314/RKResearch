module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FourthRationalTail

def delta (r : Int) : Int := 10*r*r-8*r+1

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def momentInts (r c0 scale : Int) : Int × Int × Int × Int × Int :=
  let c1 := r*c0+30*scale
  let c2 := r*c1+10*scale
  let c3 := r*c2+5*scale
  let c4 := r*c3+3*scale
  (c0,c1,c2,c3,c4)

def detE (r s c0 scale : Int) : Int :=
  let (c0,c1,c2,c3,c4) := momentInts r c0 scale
  let e1 := det3 c1 c2 (6*c1) c2 c3 (3*c2) c3 c4 (2*c3)
  let e2 := det3 c0 c2 (6*c1) c1 c3 (3*c2) c2 c4 (2*c3)
  let e3 := det3 c0 c1 (6*c1) c1 c2 (3*c2) c2 c3 (2*c3)
  (-e1)+s*e2-s*s*e3

def detH (r s c0 scale : Int) : Int :=
  let (c0,c1,c2,c3,c4) := momentInts r c0 scale
  let t0 := c1-s*c0
  let t1 := c2-s*c1
  let t2 := c3-s*c2
  let t3 := c4-s*c3
  det3 t1 (-t0) (6*t1) t2 (-t1) (3*t2) t3 (-t2) (2*t3)

def contactGrid : Bool :=
  (List.range 11).all fun (r : Nat) =>
  (List.range 4).all fun (s : Nat) =>
  (List.range 4).all fun (d : Nat) =>
    let R : Int := r
    let S : Int := s
    let D : Int := d
    detH R S (60*D) 1+(R-S)*detE R S (60*D) 1 ==
        300*(S-1)*(R-S)*(3*D*delta R+15*R-7)

def substituteGrid : Bool :=
  (List.range 13).all fun (r : Nat) =>
  (List.range 3).all fun (s : Nat) =>
    let R : Int := r
    let S : Int := s
    detE R S (60*(7-15*R)) (3*delta R) == -5400*delta R*delta S

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem determinantGrids :
    contactGrid = true ∧ substituteGrid = true := by decide

theorem gaussianDebits :
    (10*7^2-8*7*15+15^2 : Int) = -125 ∧
    (10*5-8*10+30 : Int)=0 ∧ (10*3-8*5+10 : Int)=0 ∧
    6*60^3=1296000 ∧ 1296000=100*12960 ∧
    1296000*27=5400*6480 := by decide

theorem paidDebits :
    6+5=11 ∧ 7+4=11 ∧ 8+3=11 ∧
    13+6=19 ∧ 12-2-2=8 ∧ 8-5=3 := by decide

end RKCert.Research.ERK12.FourthRationalTail
