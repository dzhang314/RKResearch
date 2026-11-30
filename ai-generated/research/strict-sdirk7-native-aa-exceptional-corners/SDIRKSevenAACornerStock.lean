module
public import SDIRKSevenAACornerStockData
public meta import SDIRKSevenAACornerStockData

@[expose] public section
namespace RKResearch.Certified.StrictSDIRK7.ExceptionalCorners

abbrev IP := List Int
def ipAdd : IP→IP→IP
  | [], b => b
  | a, [] => a
  | a::p,b::q => (a+b)::ipAdd p q

def ipSub (p q : IP) : IP := ipAdd p (q.map Int.neg)

def ipMul (p q : IP) : IP :=
  p.foldr (fun a t=>ipAdd (q.map (Int.mul a)) (0::t)) []

def bankInt (b c i : Nat) : IP :=
  ((((integerBanks[b]?).getD [])[c]?).getD [])[i]?.getD []

def scaledAffine (f r col deg : Nat) : IP×IP :=
  let a := bankInt f col deg
  let b := bankInt r col deg
  if col=2 then (a,b.map Int.neg) else (b,a.map Int.neg)

def qMul (a b : IP×IP) : List IP :=
  [ipMul a.1 b.1,ipAdd (ipMul a.1 b.2) (ipMul a.2 b.1),ipMul a.2 b.2]

def pairIndex (i : Nat) : Nat×Nat :=
  match i with | 0 => (0,1) | 1 => (0,2) | _ => (1,2)

def stockMinor (f r c d : Nat) : List IP :=
  let (c1,c2) := pairIndex c
  let (d1,d2) := pairIndex d
  let a := scaledAffine f r
  List.zipWith ipSub (qMul (a c1 d1) (a c2 d2)) (qMul (a c1 d2) (a c2 d1))

def stockDet (f r : Nat) : IP :=
  let p := stockMinor f r 0 1
  let q := stockMinor f r 1 0
  let t := stockMinor f r 1 1
  let a := fun (xs : List IP) i => (xs[i]?).getD []
  let term := fun i j => ipSub (ipMul (a q i) (a t j)) (ipMul (a q j) (a t i))
  ipAdd (ipSub (ipMul (a p 0) (term 1 2)) (ipMul (a p 1) (term 0 2)))
    (ipMul (a p 2) (term 0 1))

def cornerDetCheck (r : Nat×Nat×IP×IP×IP) : Bool :=
  let (f,g,q,s,t) := r
  let rem := ipSub (ipSub (stockDet f g) (ipMul q s)) t
  let a := -((q[1]?).getD 0)
  let b := (q[0]?).getD 0
  let c := (t[1]?).getD 0
  let d := (t[0]?).getD 0
  (q.length==3) && ((q[2]?).getD 0==1) && (t.length==2) &&
    (rem.all (·==0)) && ((d*d+a*c*d+b*c*c)!=0)

def allCornersChecked : Bool := cornerReceiptRows.all cornerDetCheck

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem allCornersChecked_exact : allCornersChecked=true := by decide

#print axioms allCornersChecked_exact

end RKResearch.Certified.StrictSDIRK7.ExceptionalCorners
end
