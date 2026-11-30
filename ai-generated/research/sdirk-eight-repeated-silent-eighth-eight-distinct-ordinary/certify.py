from source import *
from hashlib import sha256
from flint import fmpz_poly
import json,os
NAME='SDIRK8EightDistinctOrdinaryRepeatedSilentEighth';ROOT=Path(__file__).resolve().parent
def emit(dest,s):
 if os.environ.get('RK8_EMIT')=='1':dest.write_text(s)
 else:assert dest.read_text()==s
def crt(f,values):
 p=f.modulus();x=nmod_poly([0,1],p);M=x**0;C=x*0
 for h,a in values:
  q,b,_=M.xgcd(h);assert q==1 and a%p;C+=M*((b*(nmod_poly([a],p)-C))%h);M*=h
 assert M==f
 return (f.derivative()*C)%f
def vec(A,B):
 g,c,d=A.xgcd(B);assert g==1 and c*A+d*B==1;p=A.modulus();v=[[int(x) for x in j.coeffs()] for j in (A,B,c,d)];a,b,c,d=map(fmpz_poly,v);n=a*c+b*d-1;assert all(i>=0 and i%p==0 for i in n.coeffs());v.append([int(i//p) for i in n.coeffs()]);return v
def main():
 rec={}
 for p,v,u in ((1031,279,316),(1129,203,238)):
  for fr in ('star','arithmetic'):
   H,c,G,L,R=recurrence(fr,p,v,u);pairs={'OrdinalQuartic':(H,crt(H,c)),'FourthRepeat':(H,R),'LowerReverse':(H,L),'FactoredQuintic':(G,L)}
   for s,ab in pairs.items():rec[fr+s+str(p)]=p,vec(*ab)
 emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,indent=1)+'\n')
 t='''module

public import Init

/-! Repeated actual silent-eighth clock: Christoffel and ordinary fourth coefficient-field receipts. -/
@[expose] public section
namespace RKCert.Portable.'''+NAME+'''
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 14 ∧ h.length ≤ 14 ∧ u.length ≤ 14 ∧ v.length ≤ 14 ∧ a.length ≤ 28) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (28*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
'''
 for k,(p,a) in sorted(rec.items()):
  for n,b in zip('fhuva',a):t+='def '+k+n+' : List Nat := '+str(b)+'\n'
  t+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+n for n in 'fhuva')+' = true := by decide\n';print('packed',k,sha256(repr(a).encode()).hexdigest())
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
if __name__=='__main__':main()
