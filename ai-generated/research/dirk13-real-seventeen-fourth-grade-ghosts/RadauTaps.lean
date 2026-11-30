module

public import Init

@[expose] public section

namespace RKCert.DIRK13RadauTaps

def m : Nat := 40849
def x : List Nat := [0,30310,20819,9891,8685,8419,435]
def j : List Nat := [0,7,40681,1260,36649,6930,35305,1716]

def ev (a : List Nat) (z : Nat) : Nat :=
  a.foldr (fun w r => (r*z+w)%m) 0

/-- Dense low-to-high coefficients of (X−s)f over the residue field. -/
def lin (s : Nat) (a : List Nat) : List Nat :=
  (List.range (a.length+1)).map fun k =>
    ((if k=0 then 0 else (a[k-1]?).getD 0) + (m-s)*(a[k]?).getD 0)%m

def hull (v : List Nat) : List Nat := v.foldr lin [1]

/-- 420 is divisible by 1,…,7, clearing every primitive denominator. -/
def jp420 (a : List Nat) : List Nat :=
  0 :: (a.zipIdx.map fun (w,k) => (w*(420/(k+1)))%m)

theorem trial : ((List.range 202).all fun k => m % (k+2) != 0) = true := by decide

theorem split : (hull x).map (fun w => (1716*w)%m) = j := by decide

theorem distinct : x.Nodup := by decide

theorem allCardinals : (x.all fun omittedNode =>
    let h := hull (x.filter fun s => s != omittedNode)
    (ev h omittedNode != 0) && (x.tail.all fun u => ev (jp420 h) u != 0)) = true := by decide

end RKCert.DIRK13RadauTaps
