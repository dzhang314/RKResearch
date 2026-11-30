module

public import Init

@[expose] public section

namespace RKResearch.ERK12LastMinimum

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def d5 (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def subsets : List Int → List (List Int)
  | [] => [[]]
  | x::xs => let s := subsets xs; s ++ s.map (x::·)

def multiplyRoot (a : Int) : List Int → List Int
  | [] => []
  | x::xs => (-a*x)::rest x xs
where
  rest (prev : Int) : List Int → List Int
    | [] => [prev]
    | x::xs => (prev-a*x)::rest x xs

def poly (xs : List Int) : List Int :=
  xs.foldl (fun f a => multiplyRoot a f) [0,1]

def inverse (invs : List Int) (n : Nat) : Int := invs[n-1]?.getD 0

def prim (p : Int) (invs : List Int) (a : List Int) (x : Int) : Int :=
  let f := poly a
  (((List.range f.length).zip f).foldl
    (fun s (i,v) => s+v*x^(i+1)*inverse invs (i+1)) 0) % p

def roots181 : List Int := [52,81,91,101,130]
def roots43 : List Int := [2,9,22,35,42]
def inv181 : List Int := [1,91,121,136,145,151]
def inv43 : List Int := [1,22,29,11,26,36]

def validSplit (p : Nat) (rs invs : List Int) : Bool :=
  (List.range (p-2)).all (fun i => p%(i+2) != 0) &&
  decide rs.Nodup &&
  rs.length == 5 &&
  (132:Int)%Int.ofNat p != 0 &&
  rs.all (fun x => x != 0 && x != 1 && d5 x % Int.ofNat p == 0) &&
  (List.range 6).all
    (fun j => (Int.ofNat (j+1)*inverse invs (j+1)) % Int.ofNat p == 1)

theorem completeSplits :
    validSplit 181 roots181 inv181 = true ∧
    validSplit 43 roots43 inv43 = true := by decide

def reverseValues : List Int :=
  let ys := 1 :: roots181.map (fun x => (1-x)%181)
  ((subsets ys).filter (fun a => decide (a.length≤3))).flatMap
    (fun a => (ys.filter (fun y => !(a.contains y))).map (prim 181 inv181 a))

def forwardValues : List Int :=
  ((subsets (0::roots43)).filter (fun a => a.length==4)).flatMap
    (fun a => ((1::roots43).filter (fun x => !(a.contains x))).map (prim 43 inv43 a))

theorem reverseRadauCheck :
    reverseValues.length=156 ∧ reverseValues.all (·!=0)=true ∧
    reverseValues.foldl (fun a b => (a*b)%181) 1=169 := by decide

theorem forwardLobattoCheck :
    forwardValues.length=40 ∧ forwardValues.all (·!=0)=true ∧
    forwardValues.foldl (fun a b => (a*b)%43) 1=3 := by decide

theorem quietModels (k d : Nat) (hs : k+d=7) :
    6-k=d-1 := by omega

theorem sourcePlacement (earlierMasks earlierHeads origin earlier : Nat)
    (hm : earlierMasks≤2) (hh : earlierHeads≤1) (ho : origin≤1)
    (ht : earlier≤earlierMasks+earlierHeads+origin) :
    earlier+1≤5 := by omega

theorem terminalMarkerBudget (prefixSize masks origin : Nat)
    (hp : 12≤prefixSize) (hm : masks≤3) (ho : origin≤1) :
    8≤prefixSize-masks-origin := by omega

theorem rawLabelSaturation (core active labels : Nat)
    (hc : core+active=9) (hb : 9-core≤labels) (hl : labels≤active) :
    labels=active := by omega

theorem paidQuarticRawFit :
    2+4+5 ≤ 11 ∧ 2+4+4+1 ≤ 11 ∧ 2+8+1 ≤ 11 ∧
    4+7 ≤ 11 ∧ 6+5 ≤ 11 ∧ 7+4 ≤ 11 := by decide

#print axioms completeSplits
#print axioms reverseRadauCheck
#print axioms forwardLobattoCheck
#print axioms quietModels
#print axioms sourcePlacement
#print axioms terminalMarkerBudget
#print axioms rawLabelSaturation
#print axioms paidQuarticRawFit

end RKResearch.ERK12LastMinimum
