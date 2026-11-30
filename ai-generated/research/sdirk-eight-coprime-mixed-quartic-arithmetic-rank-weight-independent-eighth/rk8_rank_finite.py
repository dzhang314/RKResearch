from rk8_rank_proj import *
from fibers import NF
from flint import fmpq_poly as Qq
def unit(q):return q/next(iter(q.terms()))[1] if q else q
def exactdiv(a,b):q,z=divmod(a,b);assert not z and q*b==a;return q
@lru_cache(None)
def generic():
 ds,ns,p=base();pro=[exactdiv(z,p) for z in ns];print('residual bidegrees and pair gcds',[(z.degrees()[2:4]) for z in pro],[(i,j,pro[i].gcd(pro[j]).degrees()[2:4]) for i,j in ((0,1),(0,2),(1,2))],flush=True);return pro,p
def qnum(q):
 ds=q.to_dict();assert all(not(i or j or t or v) for i,j,k,t,v in ds);return Qq([ds.get((0,0,k,0,0),0) for k in range(1+q.degrees()[2])])
def tsnum(q):
 ds=q.to_dict();assert all(not(i or j or k or v) for i,j,k,t,v in ds);return Qq([ds.get((0,0,0,t,0),0) for t in range(1+q.degrees()[3])])
@lru_cache(None)
def local():
 Q,F,G,h,hs,J,D,A,B,*_=geometry0();pro,p=generic();nf41=next(n for n,k in p.factor()[1] if n.degrees()[2]==4);E4=NF(qnum(nf41).numer());v4=Qq([-25847,-680,5321,-578])/11522;assert E4.mul(v4,v4)==2;out=[]
 for n,k in p.factor()[1]:
  nn=qnum(n).numer();E=NF(nn);z=Qq([0,1]);vuse=v4 if nn.degree()==4 else (2-z if (z*z-4*z+2)%E.n==0 else (z-3)/2);assert E.mul(vuse,vuse)==2
  for sign in (1,-1):
   V=vuse*sign;to=lambda r:cc.from_dict({(0,0,j,0,0):c for j,c in enumerate(r.coeffs()) if c});vv=to(V);r=lambda a:sub(a,4,vv)%n;aa,bb=map(r,(A,B));
   if r(s0-aa)==0 or r(s0-bb)==0:print('exceptional fourth collides with true literal',nn.degree(),str(nn)[:45],sign,flush=True);continue
   js=r(J);c0,c1=[coef(js,1,i) for i in (0,1)];
   if not c1 and not c0:print('all fifths in rejected J seam',nn.degree(),sign,flush=True);continue
   ns=[('A',aa),('B',bb),('s',s0)];
   if c1:ns.append(('J',to(-E.mul(qnum(c0),E.iv(qnum(c1))))))
   xs=[];tally=[]
   for z0 in (Q,F,G):
    z=r(z0);pay=[]
    for lab,a in ns:
     while z and z.degrees()[1]>0 and not r(sub(z,1,a)):
      old=z;vv0=cc.constant(0);qq=cc.constant(0)
      for i in range(z.degrees()[1],0,-1):vv0=r(vv0*a+coef(z,1,i));qq+=vv0*Y**(i-1)
      z=r(qq);assert not r(old-z*(Y-a));pay.append(lab)
    xs.append(z);tally.append((pay,z.degrees()[1:4]))
   ps=[syl(xs[i],xs[j],r,coef,1) if min(xs[i].degrees()[1],xs[j].degrees()[1])>0 else (xs[i]**xs[j].degrees()[1] if xs[i].degrees()[1]==0 else xs[j]**xs[i].degrees()[1]) for i,j in ((0,1),(0,2),(1,2))];nd=[tsnum(n.resultant(z,2)).numer() for z in ps if z];g0=nd[0]
   for x in nd[1:]:g0=g0.gcd(x)
   print('exceptional fourth original finite t',nn.degree(),str(nn)[:45],sign,tally,[h.degree() for h in nd],g0.degree(),[(h.degree(),k) for h,k in g0.factor()[1]],flush=True);assert g0.degree()==0;out.append((nn,V,xs,ps,nd))
 assert len(out)==4;return out
if __name__=='__main__':local()
