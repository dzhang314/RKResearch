from pathlib import Path
import json,sys
from flint import nmod_poly as F
R=Path(__file__).resolve().parent;name='SDIRK8DepthNineNoVerticalEnds';out=R.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean');data=json.loads((R/'controls.json').read_text())
h='''module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineNoVerticalEnds

def base : Nat := 1000000000
def zeros : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % 1013 == 0) && zeros k (n / base)
def unit (k n : Nat) : Bool := ((n % base) % 1013 == 1) && zeros k (n / base)

def dot (p : Nat) (a b : List Nat) : Nat := (List.zipWith (· * ·) a b).sum % p
def lin (p r : Nat) (s : List Nat) : List Nat :=
  List.zipWith (fun a b => (a + p - (r*b)%p)%p) (0::s) (s++[0])
def scaledIntegral (p : Nat) (roots : List Nat) : Nat :=
  let coeffs := roots.foldl (fun s r => lin p r s) [1]
  (List.zipWith (fun a j => a*(40320/(j+1))) coeffs (List.range coeffs.length)).sum % p
def separate (p integral : Nat) (w : List Nat) (col : List (List Nat)) (square roots : List Nat) : Bool :=
  col.all (fun a => dot p w a == 0) && dot p w square != 0 &&
    scaledIntegral p roots == integral && integral != 0
'''
checks=[]
for i,r in enumerate(data):
 q=r['control'];p=q['p'];A=F(q['a'],p);B=F(q['b'],p);d,S,T=A.xgcd(B);assert p==1013 and d.is_one() and A*S+B*T==1 and (len(A)+len(B))*(p-1)**2<10**9
 for l,pol in zip('abst',[A,B,S,T]):h+='def '+l+str(i)+' : Nat := '+hex(sum(int(c)*10**(9*j)for j,c in enumerate(pol)))+'\n'
 checks.append('unit '+str(max(A.degree()+S.degree(),B.degree()+T.degree()))+' (a'+str(i)+'*s'+str(i)+'+b'+str(i)+'*t'+str(i)+') = true')
for r in data:
 for z in r.get('parts',[]):
  p=z['p'];checks.append('separate '+str(p)+' '+str(40320*z['nodal']%p)+' '+str(z['left'])+' '+str(z['columns'][:4])+' '+str(z['columns'][4])+' '+str(z['clocks'])+' = true')
h+='\ntheorem strictVerticalCertificates : '+' ∧\n    '.join(checks)+' := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.strictVerticalCertificates\n'
if '--emit'in sys.argv:out.write_text(h)
else:assert out.read_text()==h
print('six complete strict original cofactor Bezout controls, four five-row separators and four seven-site integrals reproduced')
