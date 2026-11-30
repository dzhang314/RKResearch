"""Entire cubic-gap arithmetic open census, honest infinity loss, original fixed/graph exceptional tests and two independent reductions."""
from planes import *
from direct_planes import direct
from fixed_true import check as fixed
from flint import fmpz_poly
import os
from hashlib import sha256
def pack(p,F,H):
 d,b,c=F.xgcd(H);assert d==1 and F*b+H*c==1
 rr=[[int(c) for c in f.coeffs()] for f in (F,H,b,c)];f,h,b,c=map(fmpz_poly,rr);a=(f*b+h*c-1).coeffs();assert all(q>=0 and q%p==0 for q in a);rr.append([int(q//p) for q in a]);return rr
def mon(a):return a/a.leading_coefficient()
def run():
 graph(); ps=plane_family();out={}
 for p,v,u in [(998244353,116195171,774263163),(469762049,156324964,236766603)]:
  z,w,mps=direct(p,v,u);ct=mps[0].context();pol=lambda z:ct.from_dict({}) if not z else None
  for j,x in enumerate(ps):
   co={}
   for (i,y,s,t,k),a in x.to_dict().items():
    tag=(0,s,t);assert not y;co[tag]=(co.get(tag,0)+int(a.p)*pow(int(a.q),-1,p)*pow(u,i,p)*pow(v,k,p))%p
   assert ct.from_dict(co)==mps[j],(p,j)
  assert [y.degree() for y in z]==[3435,2850,2850] and [q.degree() for q in w]==[3432,2862,2862]
  nominal=[3480,2886,2886]
  for kind,ls,expected in [('fourth',w,388),('terminal',z,404)]:
   G=ls[0].gcd(ls[1]).gcd(ls[2]);H=[divmod(q,G) for q in ls];assert all(rr.is_zero() for _,rr in H);A,B,C=[q for q,_ in H];assert A.gcd(B).gcd(C)==1
   k=next(k for k in range(30) if A.gcd(B+k*C)==1);degree=G.degree();inf=min(n-z.degree() for n,z in zip(nominal,ls))
   assert degree+inf==expected;print('degree of reduced homogeneous gcd = finite + infinity; complete cap',p,kind,degree,inf,expected,'quotient-linear-combination',k,flush=True)
   if kind=='fourth':out[p]=pack(p,A,B+k*C)
 for p in (65537,65521,12289):fixed(p)
 return out
def main():
 from packed_public import emit
 TR=run();s=emit(TR)
 path=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8ArithmeticFiniteWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':path.write_text(s)
 else:assert path.read_text()==s
 print('two full univariate quotient unit receipts and downstream cardinal-arithmetic gate',len(s),flush=True)
if __name__=='__main__':main()
