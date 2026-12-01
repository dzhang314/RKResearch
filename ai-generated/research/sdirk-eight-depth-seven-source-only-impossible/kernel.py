from flint import nmod_poly as P
from pathlib import Path
import sys,json
R=Path(__file__).resolve().parent;n='SDIRK8DepthSevenSourceOnly';d=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def ns(t):return '['+','.join(map(str,t))+']'
z='''module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenSourceOnly

structure BezoutControl where
  prime : Nat
  grade : Nat
  a : List Nat
  b : List Nat
  s : List Nat
  t : List Nat

def convolutionAt (a b : List Nat) (k : Nat) : Nat :=
  ((List.range (k+1)).map (fun j => a.getD j 0 * b.getD (k-j) 0)).sum

def isUnitIdentity (c : BezoutControl) : Bool :=
  c.a.length == c.grade+1 && c.b.length == c.grade+1 &&
  c.s.length ≤ c.grade && c.t.length ≤ c.grade &&
  c.a.getD c.grade 0 % c.prime != 0 && c.b.getD c.grade 0 % c.prime != 0 &&
  (List.range (2*c.grade+1)).all (fun k =>
    (convolutionAt c.a c.s k + convolutionAt c.b c.t k) % c.prime == (if k == 0 then 1 else 0))

def phases : List BezoutControl := [
'''
r=[]
for t in json.loads((R/'controls.json').read_text()):
 p=t['p']
 for arr in [t['Q']]+[e['F'] for e in t['exception']]:
  a,b=[P(v,p) for v in arr];g,u,v=a.xgcd(b);assert g.is_one() and u*a+v*b==1
  r.append('  ⟨'+', '.join([str(p),str(a.degree()),*map(ns,[a,b,u,v])])+'⟩')
z+=',\n'.join(r)+''']

theorem sourceOnlyControlBezout : phases.length = 9 ∧ phases.all isUnitIdentity = true := by decide

end RKCert.Portable.SDIRK8DepthSevenSourceOnly

#print axioms RKCert.Portable.SDIRK8DepthSevenSourceOnly.sourceOnlyControlBezout
'''
if '--emit' in sys.argv:d.write_text(z)
else:assert d.read_text()==z
print('all nine full-degree polynomial controls match source-linked finite Bezout receipts')
