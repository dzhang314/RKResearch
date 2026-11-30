from fifth import bridge
from sixth import *
from saturation import original
from pathlib import Path
import sys,json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
NAME='SDIRK8OneFrontCoprimeSymmetricStarSlice'
def emitstock(rec):
 t='''module

public import Init

/-! Complete symmetric quadratic fifth and star rear: two-slope, étale and true sixth Bézout receipts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8OneFrontCoprimeSymmetricStarSlice
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounds : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounds k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 700*(p-1)^2 < base) && bounds 350 p f && bounds 350 p h &&
  bounds 350 p u && bounds 350 p v && bounds 700 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,aa) in sorted(rec.items()):
  for k,row in zip('fhuva',aa):
   assert len(row)<=(700 if k=='a' else 350) and all(0<=a<2**40 for a in row);z=sum(a<<(40*i) for i,a in enumerate(row));assert [(z>>(40*j))%2**40 for j in range(len(row))]==row;t+='def '+nm+k+' : Nat := '+hex(z)+'\n'
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(nm+k for k in 'fhuva')+' = true := by decide\n';print('symmetric fifth bounded scalar/chronology arithmetic receipt',nm,hashlib.sha256(repr(aa).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
def main():
 import sympy as sy
 s,j=bridge();r,h,q=original();f,guards,params=geom()
 keys=['diag','pole','qx'];P=[f,*[guards[k] for k in keys]];D=[primitive_int(z.norm()) for z in P];radial=ZP([1])
 for u in D:
  v=rad(u);radial*=v//radial.gcd(v)
 assert radial.degree()==328 and [z.degree() for z in D]==[594,2,136,34]
 def dig(z):return hashlib.sha256(str([str(t) for t in z.a.coeffs()]+['v']+[str(t) for t in z.b.coeffs()]).encode()).hexdigest()
 print('genuine coordinate hashes for source determinant, regular projection, final pole divisor and complement',*[dig(z) for z in (f,r,h,q)],flush=True)
 def cv(f,p,v):
  def c(t):
   t=t.as_expr();A=t.coeff(sy.sqrt(2),0);B=t.coeff(sy.sqrt(2));u=A+2*v*B;return int(u.p)*pow(int(u.q),-1,p)%p
  return nmod_poly([c(f.nth(i)) for i in range(f.degree()+1)],p)
 rec={}
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  rr=nmod_poly([int(a) for a in radial.coeffs()],p);assert rr.degree()==328;rec['allRootSeparationAt'+str(p)]=(p,vec(rr,rr.derivative()))
  for v in vs:
   assert (2*v*v)%p==1;tag='v'+str(v)+'At'+str(p)
   a,b=cv(s,p,v),cv(j,p,v);assert (a.degree(),b.degree())==(7,9);rec[tag+'FifthSlopes']=(p,vec(a,b))
   raw=red(f,p,v);fp=raw//raw.gcd(raw.derivative());assert raw.degree()==297 and fp.degree()==183
   good=red(r,p,v);assert good.degree()==97;good=good/good.leading_coefficient();assert good==analyze(p,v)
   rows=residual(p,v,good);rec[tag+'TrueSixth']=(p,vec(good,crt(good,rows)))
 assert len(rec)==10;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');emitstock(rec)
if __name__=='__main__':main()
