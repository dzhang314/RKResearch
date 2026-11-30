module

public import Init

@[expose] public section

namespace RKResearch.ERK12SoleGhostDormantHankel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def m (x : Int) : Int := x % 239
def mul (a b : Int) : Int := m (a*b)
def inv (x : Int) : Int :=
  let a := m x
  let a2 := mul a a
  let a4 := mul a2 a2
  let a8 := mul a4 a4
  let a16 := mul a8 a8
  let a32 := mul a16 a16
  let a64 := mul a32 a32
  let a128 := mul a64 a64
  mul (mul (mul (mul (mul a128 a64) a32) a8) a4) a

def div (a b : Int) : Int := mul a (inv b)
def D (x : Int) : Int := -1+x*(20+x*(-120+x*(300+x*(-330+x*132))))
def roots : List Int := [61,99,120,141,179]

theorem splitGuard :
    roots.Nodup ∧
    (roots.map (fun x => m (D x)) = [0,0,0,0,0]) ∧
    (roots.all (fun x => x != 0 && x != 1) = true) ∧ m 132 ≠ 0 := by decide

def cf (a : List Int) (i : Nat) : Int := a[i]?.getD 0
def det3 (a b c : List Int) : Int :=
  let u := cf a; let v := cf b; let w := cf c
  m (u 0*(v 1*w 2-v 2*w 1) -
     u 1*(v 0*w 2-v 2*w 0) +
     u 2*(v 0*w 1-v 1*w 0))

def del (i : Nat) (a : List Int) : List Int := (a.take i) ++ (a.drop (i+1))
def det4 (a b c d : List Int) : Int :=
  m (cf a 0 * det3 (del 0 b) (del 0 c) (del 0 d) -
     cf a 1 * det3 (del 1 b) (del 1 c) (del 1 d) +
     cf a 2 * det3 (del 2 b) (del 2 c) (del 2 d) -
     cf a 3 * det3 (del 3 b) (del 3 c) (del 3 d))

def J (x : Int) : List Int :=
  (List.range 5).map (fun j => div (m (x^(j+1))) (Int.ofNat (j+1)))
def R (x : Int) : List Int :=
  (List.range 5).map (fun j => div (1-m (x^(j+1))) (Int.ofNat (j+1)))

def e0 : List Int := [1,0,0,0,0]
def e1 : List Int := [1,1,1,1,1]
def restriction (a f : List Int) : List Int :=
  (List.range 3).map (fun j => m (cf f 0 * cf a j + cf f 1 * cf a (j+1) +
                                     cf f 2 * cf a (j+2)))
def subEval (a : List Int) (k : Int) (ev : List Int) : List Int :=
  a.zipWith (fun u v => m (u-k*v)) ev

def oneCase (x t q z : Int) : Int × Int × Int :=
  let jx := J x; let jt := J t
  let rz := R z; let rq := R q
  let f := [0,-x,1]; let g := [-z,1+z,-1]
  let left := restriction jx f; let right := restriction rz g
  let targetL := restriction jt f; let targetR := restriction rq g
  let denB := det3 left (restriction e1 f) targetL
  let denA := det3 (restriction e0 g) right targetR
  let beta := div (det3 left (restriction rz f) targetL) denB
  let alpha := div (det3 (restriction jx g) right targetR) denA
  let a := subEval jx alpha e0
  let b := subEval rz beta e1
  (denB, denA, det4 (a.drop 1) (b.drop 1) (a.take 4) (b.take 4))

def prependRemainder (a : Int) : List (Int × List Int) → List (Int × List Int)
  | [] => []
  | (b,bs)::rs => (b,a::bs)::prependRemainder a rs

def picks : List Int → List (Int × List Int)
  | [] => []
  | a::as => (a,as)::prependRemainder a (picks as)

def inventory : Nat × Int × Int × Int :=
  (picks roots).foldl (fun initial (x, afterX) =>
    (picks afterX).foldl (fun inner (t, afterT) =>
      (picks afterT).foldl (fun mid (q, afterQ) =>
        afterQ.foldl (fun acc z =>
          let (l,r,f) := oneCase x t q z
          (acc.1+1,mul acc.2.1 l,mul acc.2.2.1 r,mul acc.2.2.2 f)) mid) inner)
      initial) (0,1,1,1)

theorem allPhysicalOrders : inventory = (120,145,145,109) := by decide

end RKResearch.ERK12SoleGhostDormantHankel

#print axioms RKResearch.ERK12SoleGhostDormantHankel.splitGuard
#print axioms RKResearch.ERK12SoleGhostDormantHankel.allPhysicalOrders
