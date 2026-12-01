from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq,nmod_poly,nmod_mpoly_ctx
from collections import Counter
from functools import lru_cache
C=fmpq_mpoly_ctx.get(('Y','g'));Y,g=C.gens();o=C.constant(1);z0=o-1
L=lambda t:((((70*t-140)*t+90)*t-20)*t+1)
Lp=lambda t:((280*t-420)*t+180)*t-20
L3=lambda t:1680*t-840
hc=lambda t:(6-18*t+9*t*t-t**3)/8
def dv(a,b):q,r=divmod(a,b);assert r.is_zero();return q
def cfs(a):
 return [C.from_dict({(0,j):v for (k,j),v in a.to_dict().items() if k==i}) for i in range(a.degrees()[0]+1)]
def at(a,s):
 z=z0
 for b in cfs(a)[::-1]:z=z*s+b
 return z
def uni(a):
 assert a.degrees()[0]==0
 return fmpq_poly([a.to_dict().get((0,i),0) for i in range(a.degrees()[1]+1)])
def lift(P):return C.from_dict({(0,i):v for i,v in enumerate(P.coeffs())})
def atfrac(a,n,d):
 v=cfs(a);return sum((v[i]*n**i*d**(len(v)-1-i) for i in range(len(v))),z0)
@lru_cache(None)
def models():
 x=1-g;z=1-2*g
 td=70*g**4;tn=g*Lp(z)+L(z)-2*L(x);kn=2*td-tn
 ln=td*Lp(z)+g*g*tn*L3(z)/6
 T=kn*L(x)+ln*(g*Y-x)
 E2=Y**2-4*Y+2;M=L(g*Y)%E2;N=(Y*L(g*Y))%E2;rhs=((Y-1)*T/2)%E2
 v,w,b=map(cfs,(M,N,rhs));det=v[0]*w[1]-v[1]*w[0]
 p0=b[0]*w[1]-b[1]*w[0];p1=v[0]*b[1]-v[1]*b[0]
 P=p0+p1*Y;TT=det*T;Q=dv(P*L(g*Y)-TT*hc(Y),E2);cf=cfs(Q);assert len(cf)==4 and cf[3]==70*g**4*p1
 d2=(1680*g**4-840*g**3+180*g*g-20*g+1)/4;d1=-1680*g**4+1050*g**3-270*g*g+35*g-2;d0=(2520*g**4-1680*g**3+540*g*g-120*g+11)/4
 ee=-d1;ff=d2
 # third root in addition to actual distinct s,y.
 nn=-cf[2]*ff-ee*cf[3];dd=ff*cf[3]
 cubic=uni(atfrac(Q,nn,dd))
 y=(3*Y-1)/2;amp=cf[1]+cf[2]*(Y+y)+cf[3]*(Y*Y+Y*y+y*y)
 U=4*(1-2*d0)/3+8*(d2-70*g**4)*y+4*(d2*Y**2+d1*Y+d0)*(5-Y)/3
 V=d2*(Y+y)+d1
 A5=U*amp-V*at(TT,y);linear=uni(Q.resultant(A5,0))
 for lab,raw,extra in [('cubic',cubic,[ff]),('line',linear,[])]:
  res=raw;done=[];assert res.degree()==(76 if lab=='cubic' else 140);print(lab,'raw degree',res.degree(),flush=True)
  for name,v in [('g',g),('k',kn),('sigma_slope',ln),('Gauss_front',det),('P_slope',p1),('Lx',L(x))]+[('d2',v) for v in extra]:
   h=uni(v);k=Counter()
   while res.degree()>=1:
    gg=res.gcd(h)
    if gg.degree()<=0:break
    vnew,rem=divmod(res,gg);assert rem.is_zero() and vnew*gg==res;res=vnew;k[gg.degree()]+=1
   if k:done.append((name,sorted(k.items())));print('paid',name,sorted(k.items()),flush=True)
  res=res/res.leading_coefficient()
  assert done==[('g',[(1,11 if lab=='cubic' else 9)]),('k',[(4,1 if lab=='cubic' else 2)]),('P_slope',[(12,3)])]
  assert res.degree()==(25 if lab=='cubic' else 87) and [(v.degree(),e) for v,e in res.factor()[1]]==[(res.degree(),1)]
  print('retained',res.degree(),[(h.degree(),e) for h,e in res.factor()[1]],flush=True)
  yield lab,cubic if lab=='cubic' else linear,res,(x,z,td,tn,kn,ln,T,det,P,TT,Q,A5,nn,dd,ee,ff)
if __name__=='__main__':list(models())
