from certify import generate,D
from flint import nmod_poly as P
from pathlib import Path
import sys
name='SDIRK9ThirdRegularSecondDefects'
def run():
 cs=generate();s='''module

public import Init

/-! Independent finite-field exact polynomial Bezout replays for the two complete norms and the equal-defect scalar. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdRegularSecondDefects
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def check (p x : Nat) (f g a b : List Nat) : Bool :=
  (val f x p * val a x p + val g x p * val b x p)%p == 1
''';i=0
 for prime in (233,1009):
  p=lambda v:P([int(a.p)*pow(int(a.q),-1,prime)%prime for a in v],prime);f=p(D)
  for n in cs:
   g=p(n);h,a,b=f.xgcd(g);assert h.is_one()and g.degree()==n.degree()and f.degree()==8;cf=lambda v:list(map(int,v));d=max((a*f).degree(),(b*g).degree());assert d<prime
   for t,v in zip('fgab',(f,g,a,b)):s+=f'def {t}{i} : List Nat := {cf(v)}\n'
   for j in range(0,d+1,4):s+=f'theorem unit{i}_{j} : (List.range {min(4,d+1-j)}).all (fun k => check {prime} (k+{j}) f{i} g{i} a{i} b{i}) = true := by decide\n'
   i+=1
 s+='end RKCert.Portable.'+name+'\nend\n';root=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if '--emit'in sys.argv:root.write_text(s)
 else:assert root.read_text()==s
 print('six full-degree polynomial Bezout receipts, complete evaluation windows',s.count('\ntheorem '))
if __name__=='__main__':run()
