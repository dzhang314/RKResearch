from flint import nmod_poly as F
from pathlib import Path
from fractions import Fraction
import sys,json
name='SDIRK9ThirdRegularOneParameter'
def run():
 dat=json.loads(Path(__file__).with_name('parameter.json').read_text())
 s='''module

public import Init

/-! Finite checks for the two full-degree slope/no-common-root specializations. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdRegularOneParameter
def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun c s => (c+x*s)%p) 0
def unitP (p x : Nat) (u v a b : List Nat) : Bool := (hor u x p*hor a x p+hor v x p*hor b x p)%p == 1
'''
 for p,q in ((103,11),(331,17)):
  def co(n):x=Fraction(n);return x.numerator*pow(x.denominator,-1,p)%p
  def val(a,q):return sum(co(n)*pow(q,i,p)for i,n in enumerate(a))%p
  a,b=[F([val(row,q)for row in dat[tag]],p)for tag in('product_num','product_den')];assert (a.degree(),b.degree())==(3,2);h,x,y=a.xgcd(b);assert h.is_one();bound=max((a*x).degree(),(b*y).degree());assert bound<p
  s+=f'theorem unit{p} : (List.range {bound+1}).all (fun j => unitP {p} j {list(map(int,a))} {list(map(int,b))} {list(map(int,x))} {list(map(int,y))}) = true := by decide\n'
 s+='end RKCert.Portable.'+name+'\nend\n';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('two complete full-degree slope/intercept polynomial Bezout evaluation windows')
if __name__=='__main__':run()
