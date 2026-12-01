"""Lossless transport of p=97 affine product measurements and the true final quotient-ring Bezout."""
from pathlib import Path
import json,os
R=Path(__file__).resolve().parent;d=json.loads((R/'proof-place.json').read_text())
def enc(z):return str(z).replace(' ','')
s='''module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenDoubleOneTwoImpossible

def p : Nat := 97
def ev (q : List Nat) (x : Nat) := q.foldr (fun a b => (a+x*b)%p) 0
def prodMod (q : List Nat) := q.foldl (fun a b => (a*b)%p) 1
def mulPoly (a b : List Nat) : List Nat :=
  (List.range (a.length+b.length-1)).map fun k =>
    ((List.range (k+1)).foldl (fun t i => t+a[i]?.getD 0*b[k-i]?.getD 0) 0)%p
'''
for k,n,kind in [('h','hs','List Nat'),('nu','nu','List Nat'),('A','a','List Nat'),('U','u','List (List Nat)'),('m','m','List (List Nat)'),('F','fs','List (List Nat)'),('left','left','List Nat'),('right','right','List Nat')]:s+='def '+n+' : '+kind+' := '+enc(d[k])+'\n'
s+='''def directly (k x : Nat) :=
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
'''
p=R.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthSevenDoubleOneTwoImpossible.lean'
if os.environ.get('RK8_EMIT')=='1':p.write_text(s)
else:assert s==p.read_text()
print('five affine endpoint-weight products, both true padded polynomials and the coprime coefficient receipt transported')
