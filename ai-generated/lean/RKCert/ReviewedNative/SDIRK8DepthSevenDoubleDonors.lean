module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenDoubleDonors

def mulPoly (p : Nat) (a b : List Nat) : List Nat :=
  (List.range (a.length+b.length-1)).map fun k =>
    ((List.range (k+1)).foldl (fun t i => t + a[i]?.getD 0 * b[k-i]?.getD 0) 0) % p

def unitPair (p : Nat) (q a b : List Nat) : Bool :=
  let s := mulPoly p [4,3,p-6,1] a
  let t := mulPoly p q b
  ((s.zipWith (fun x y => (x+y)%p) t) == [1,0,0,0,0])

theorem BothOriginalNodalControls :
    unitPair 101 [79,10,17] [8,61] [6,70,38] = true ∧
    unitPair 103 [26,13,19] [22,2] [64,84,27] = true := by decide

end RKCert.Portable.SDIRK8DepthSevenDoubleDonors
#print axioms RKCert.Portable.SDIRK8DepthSevenDoubleDonors.BothOriginalNodalControls
