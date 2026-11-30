from finite import *
from hashlib import sha256
from flint import fmpz_poly
import json,os
NAME='SDIRK8UndetectedFiveOrdinaryFifthSilentEighth'
ROOT=Path(__file__).resolve().parent
def emit(dest,content):
 if os.environ.get('RK8_EMIT')=='1':dest.write_text(content)
 else:assert dest.read_text()==content
def vec(f,h):
 g,b,c=f.xgcd(h);assert g==1 and f*b+h*c==1;p=f.modulus()
 v=[[int(z) for z in poly.coeffs()] for poly in (f,h,b,c)];F,H,B,C=map(fmpz_poly,v);A=F*B+H*C-1
 assert all(z>=0 and z%p==0 for z in A.coeffs());v.append([int(z//p) for z in A.coeffs()]);return v
def crt(f,values):
 p=f.modulus();x=nmod_poly([0,1],p);m=x**0;b=x*0
 for q,y in values:
  g,u,_=m.xgcd(q);assert g==1 and y%p;b+=m*((u*(nmod_poly([y],p)-b))%q);m*=q
 assert m==f
 return (f.derivative()*b)%f
def main():
 rec={}
 for p,v,u in ((1031,279,316),(1129,203,238)):
  for fr in ('star','arithmetic'):
   for g in ('cubic','noncubic'):
    f,c,outer=run(fr,p,v,u,g);rec[fr+g+'Sixth'+str(p)]=(p,vec(f,crt(f,c)))
    if outer:rec[fr+'NoncubicOuter'+str(p)]=(p,vec(*outer))
 emit(ROOT/'receipts.json',json.dumps(rec,indent=1,sort_keys=True)+'\n')
 code='''module

public import Init

/-! Full projected diagonals and actual sixth-stage obstructions at the undetected silent fourth and eighth. -/
@[expose] public section
namespace RKCert.Portable.''' + NAME + '''
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^48)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 190 ∧ h.length ≤ 190 ∧ u.length ≤ 190 ∧ v.length ≤ 190 ∧ a.length ≤ 380) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^48)) && decide (380*(p-1)^2 < 2^48) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
'''
 for k,(p,a) in sorted(rec.items()):
  for n,b in zip('fhuva',a):code+='def '+k+n+' : List Nat := '+str(b)+'\n'
  code+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+n for n in 'fhuva')+' = true := by decide\n'
  print('packed',k,sha256(repr(a).encode()).hexdigest())
 code+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),code)
if __name__=='__main__':main()
