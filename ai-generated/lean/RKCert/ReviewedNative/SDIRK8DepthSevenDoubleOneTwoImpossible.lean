module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenDoubleOneTwoImpossible

def p : Nat := 97
def ev (q : List Nat) (x : Nat) := q.foldr (fun a b => (a+x*b)%p) 0
def prodMod (q : List Nat) := q.foldl (fun a b => (a*b)%p) 1
def mulPoly (a b : List Nat) : List Nat :=
  (List.range (a.length+b.length-1)).map fun k =>
    ((List.range (k+1)).foldl (fun t i => t+a[i]?.getD 0*b[k-i]?.getD 0) 0)%p
def hs : List Nat := [59,16,70,88,66]
def nu : List Nat := [32,35,15,29,55]
def a : List Nat := [94,47]
def u : List (List Nat) := [[45,64],[68,29],[77,6],[74,1],[35,52]]
def m : List (List Nat) := [[6,55],[26,24],[39,78],[53,89],[70,66]]
def fs : List (List Nat) := [[10,9,49,1,88,72],[35,93,0,90,71,87]]
def left : List Nat := [26,47,15,31,22]
def right : List Nat := [12,45,66,36,42]
def directly (k x : Nat) :=
  let ms := m.map (fun q => ev q x)
  let us := u.map (fun q => ev q x)
  let terms := (List.range 5).map (fun i =>
    (9*(hs[i]!)^k*(nu[i]!)^2*us[i]!*prodMod ((List.range 5).filterMap (fun j => if i==j then none else some ms[j]!)))%p)
  (a[k]!*prodMod ms+terms.foldl (·+·) 0)%p
theorem TrueFiveByFive :
    ((List.range p).all (fun x => (List.range 2).all (fun k => ev fs[k]! x==directly k x))) = true ∧
    (mulPoly fs[0]! left).zipWith (fun x y => (x+y)%p) (mulPoly fs[1]! right) =
      [1,0,0,0,0,0,0,0,0,0] := by decide
end RKCert.Portable.SDIRK8DepthSevenDoubleOneTwoImpossible
#print axioms RKCert.Portable.SDIRK8DepthSevenDoubleOneTwoImpossible.TrueFiveByFive
