from pathlib import Path
from flint import nmod_poly as P
import sys,json
here=Path(__file__).resolve().parent;n='SDIRK9ThirdLateSinkNonzeroCoupling';dest=here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s='''module

public import Init

/-! Coefficient-level Bezout receipts for the fourth and fifth sink-match couplings. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdLateSinkNonzeroCoupling
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a z => (a+x*z)%p) 0
def check (f g a b : List Nat) (p lo n : Nat) : Bool :=
  (List.range n).all fun j => ((val f (lo+j) p)*(val a (lo+j) p)+(val g (lo+j) p)*(val b (lo+j) p))%p == 1
'''
t=0
for key,D in sorted(json.loads((here/'controls.json').read_text()).items(),key=lambda it:int(it[0])):
 p=int(key)
 for j,z in enumerate(D[0]):
  f,g,A,B=[P(z[h],p)for h in ('f','g','a','b')];assert f*A+g*B==P([1],p);deg=max((f*A).degree(),(g*B).degree(),0)
  tag=f'{p}p{j}';assert deg<p
  for h,v in zip(('f','g','a','b'),(f,g,A,B)):s+=f'def {h}{tag} : List Nat := {list(map(int,v))}\n'
  for i in range(0,deg+1,8):
   s+=f'theorem c{tag}d{i} : check f{tag} g{tag} a{tag} b{tag} {p} {i} {min(8,deg+1-i)} = true := by decide\n';t+=1
s+='end RKCert.Portable.'+n+'\nend\n'
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print(t,'finite evaluation windows for eight full-degree Bezout polynomial identities')
