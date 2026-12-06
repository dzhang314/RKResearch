from flint import nmod_poly
from itertools import permutations,combinations
from collections import Counter
p=10000019
z=nmod_poly([0,1],p);one=z**0
iv=lambda x:pow(x%p,-1,p)
r=lambda x,y:x*iv(y)%p
R=[6975565,5512784,5000010,4487236,3024455];rho=4417259
def build(t,e,h,a,b,ws,ret=False):
 s=r(e,2);xs=[1,2,h,a,b];assert len(set([0,*xs]))==6
 B=z*z*(z-2)**2*iv(4);J=B.integral()*r(5,4)
 G=(z-h)*B;S=J-r(5,4)*G;N=z*(z-1)*(z-2)*(z-h)*(z-a)
 m=s*z*(132*(s*z)**5-330*(s*z)**4+300*(s*z)**3-120*(s*z)**2+20*s*z-1)
 known=[m,N.integral(),S.integral()]
 vals=lambda P:[int(P(x)) for x in xs]
 g1=int(G(1))
 w1,wa,wb=ws
 if wb: ua=z;ub=-(w1*g1+wa*z)*iv(wb)
 else: assert wa;ua=one*r(-w1*g1,wa);ub=z
 us=[g1*one,0*one,0*one,ua,ub]
 L=[]
 for i,x in enumerate(xs):
  pol=z
  for u in xs:
   if u!=x:pol=pol*(z-u)
  L.append(pol*iv(int(pol(x))))
 ig=[sum((q*int(V.integral()(x)) for q,V in zip(us,L)),0*one) for x in xs]
 qq=vals(S);cc=[];ds=[]
 for vs in [[v*one for v in vals(P)]for P in known]+[ig]:
  d2=3*vs[1];dh=vs[2]*iv(qq[2]);slope=(dh-d2)*iv(h-2)
  D=[d2+(x-2)*slope for x in xs]
  x1=vs[0]-D[0]*qq[0];xa=vs[3]-D[3]*qq[3];xb=vs[4]
  cc.append((a-1)*g1*ua*xb+(1-b)*g1*ub*xa+(b-a)*ua*ub*x1);ds.append(D[4])
 s0=(w1==0)
 fs=[ds[i]*cc[j]-ds[j]*cc[i] for i,j in combinations(range(4),2)]
 if s0:
  assert all(f%z==0 for f in fs);fs=[f//z for f in fs]
 d=ua.degree()+ub.degree();cap=[d,d,d+1,d,d+1,d+1];cap=[x-int(s0) for x in cap]
 gg=fs[0].gcd(fs[1]).gcd(fs[2]).gcd(fs[3]).gcd(fs[4]).gcd(fs[5])
 dsf=tuple(f.degree()for f in fs)
 if ret:return fs,gg,dsf,cap
 return (max(f.degree()-d for f,d in zip(fs,cap)),gg.degree(),tuple(dsf))
def main():
 import sympy as S
 x,yy=S.symbols('x y');bb=x*x*(x-2)**2/4;jj=5*S.integrate(bb,x)/4
 integ=lambda Q:S.integrate(Q,(x,0,yy))
 he=S.factor(2*integ(x*bb)/integ(bb)-yy);pn=x*(x-1)*(x-2)*(x-he)
 assert S.factor(integ(x*pn)-yy*integ(pn))==0
 assert S.factor(integ(pn)-yy**3*(6*yy**4-60*yy**3+225*yy**2-360*yy+200)/(60*(3*yy**2-15*yy+20)))==0
 hh=S.symbols('h');assert S.expand(S.integrate(jj-S.Rational(5,4)*(x-hh)*bb,(x,0,2))-hh/3)==0
 assert S.isprime(p) and rho*rho%p==15 and len(set(R))==5
 assert all((132*t**5-330*t**4+300*t**3-120*t*t+20*t-1)%p==0 for t in R)
 for e in R:
  for Y in [1,*R]:
   if Y==e:continue
   y=2*Y*iv(e)%p
   assert (y*(3*y*y-15*y+20)*(6*y**4-60*y**3+225*y*y-360*y+200))%p
 for e in R:
  for t in R:
   I=lambda j:(t**(j+3)*iv(j+3)-2*e*t**(j+2)*iv(j+2)+e*e*t**(j+1)*iv(j+1))%p
   H=r(I(3),I(2));G=[t*(1+j*rho*iv(5))*iv(2)%p for j in (-1,0,1)]
   assert (H in G)==(e==t)
   if e==t:assert H==G[1]
 print('Exact four-label nodal identity forces a=y; all 25 eligible endpoint denominators are units. I_S(2)=h/3.')
 print('The donor weighted mean is its midpoint for e=t and is not Gaussian for any of the 20 distinct e,t pairs.')
 ct=Counter();bad=[]
 for t in R:
  G=[t*(1+j*rho*iv(5))*iv(2)%p for j in (-1,0,1)]
  for e in R:
   s=r(e,2)
   if e!=t:
    for ix in permutations(range(3)):
     ls=[r(G[j],s)for j in ix]
     a=build(t,e,*ls,(0,(5,8,5)[ix[1]],(5,8,5)[ix[2]]))
     ct['d',a]+=1
     if a[:2]!=(0,0):bad.append((t,e,ls,a))
   else:
    for u in R:
     half=(1-r(u,2))%p
     for ix in permutations(range(3)):
      L=[r(q,s)for q in (G[0],G[2],half)]
      ls=[L[j] for j in ix]
      a=build(t,e,*ls,(8,(5,5,0)[ix[1]],(5,5,0)[ix[2]]))
      ct['m',a]+=1
      if a[:2]!=(0,0):bad.append((t,e,ls,a))
 assert not bad and sum(n for (k,_),n in ct.items() if k=='d')==120 and sum(n for (k,_),n in ct.items() if k=='m')==150
 print('All 120 distinct e,t configurations and 150 e=t prescribed-half configurations have joint amplitude gcd 1 and a full-degree anchor.')
 print('The four distinct reduced degree patterns, in pair order:',sorted({v[2] for (_,v) in ct}))
if __name__=='__main__':main()
