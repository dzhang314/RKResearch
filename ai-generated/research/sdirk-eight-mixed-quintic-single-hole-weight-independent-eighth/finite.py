"""Two complementary specializations, with original characteristic-zero degrees for each."""
from single import *
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-eighth-single-hole-clocks-finite'))
from clocks import res,qres,pg,uni,spanning,nonnull
from flint import fmpz_poly,fmpz
from hashlib import sha256

def digest(fs):return sha256(';'.join(','.join(str(int(v)) for v in a.coeffs()) for a in fs).encode()).hexdigest()
@lru_cache(None)
def center(front):
 ar,F,V,T,N,Q,caps=inputs(front);f,v,t,n,q=[at(z,zero,3) for z in (F,V,T,N,Q)];base=res(f,t,5);assert (f.degrees()[5],t.degrees()[5])==(3,6)
 if ar:assert base.degrees()[4]==12 and q.degrees()[4]==2;base=qres(q,base)
 d=base.degrees()[2];o=min(k[2] for k in base.to_dict());divd=div(base,g**o);assert (d,o)==((228,42) if ar else (90,21)) and coeff(divd,2,0) and divd.degrees()[2]==d-o
 print('true vertical first projector and exact g-adic valuation',front,d,o,flush=True);return f,v,t,n,q,base,divd

def scalar(front,p,v,u):
 assert fmpz(p).is_prime() and (2*v*v-1)%p==(u**3-4*u*u-u+2)%p==0 and 4*v%p and (3*u*u-8*u-1)%p
 ar,F,V,T,N,Q,caps=inputs(front);assert tuple(caps)=={'starCubic':([96,12],[120,21]),'starNoncubic':([96,30],[120,42]),'arithmetic':([240,66],[296,91])}[front];height=caps[0][0]*caps[1][1]+caps[0][1]*caps[1][0]
 def out(f,z,t,n,q):
  assert (f.degrees()[2],t.degrees()[2],z.degrees()[2],n.degrees()[2])==(3,6,3,7);B=f.resultant(t,2);L=z.resultant(n,2)
  if ar:assert (q.degrees()[1],B.degrees()[1],L.degrees()[1])==(2,12,14);B,L=q.resultant(B,1),q.resultant(L,1)
  return B,L
 Z=[mod(z,(p,v,u,1)) for z in (F,V,T,N,Q)];a,l=[un(x,p) for x in out(*Z)];assert (a.degree(),l.degree())==(caps[0][1],caps[1][1]);assert a.gcd(l).degree()==0
 zl=list(map(lambda z:pg(z,p,v,u),center(front)));B,L=out(*zl[:5]);assert B==zl[5];bb,ll=[uni(x,p) for x in (zl[6],L)];assert bb[0] and bb.degree()==(186 if ar else 69) and ll.degree()<=caps[1][0];assert bb.gcd(ll).degree()==0
 print('single-hole diagonal cap / max individual fourth clocks',front,height,max(a.degree(),l.degree()),flush=True)
 rep=[]
 for ax,f,z in (('height',a,l),('vertical',bb,ll)):
  d,j,k=f.xgcd(z);assert d==1 and f*j+z*k==1;res=[f,z,j,k];print('coefficientwise pair',p,front,ax,f.degree(),z.degree(),digest(res),flush=True)
  ls=[[int(c) for c in w.coeffs()] for w in res];a0,b0,c0,d0=map(fmpz_poly,ls);i0=a0*c0+b0*d0-1;assert all(i>=0 and i%p==0 for i in i0.coeffs());ls.append([int(i//p) for i in i0.coeffs()]);rep.append((ax,ls))
 return rep
