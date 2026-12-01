from flint import nmod_poly,nmod_mpoly_ctx
from math import prod
from itertools import product
from pathlib import Path
import json
def go(p,v,u,star):
 I=lambda a:pow(a,-1,p);R=nmod_mpoly_ctx.get(('X','g','s','y'),p);X,g,s,y=R.gens();one=R.constant(1);o=one-1;E=lambda q:(q if hasattr(q,'degrees') else R.constant(int(q)%p))
 def div(a,b):q,r=divmod(a,b);assert not r;return q
 def coef(a,j,k):return R.from_dict({tuple(0 if i==j else h for i,h in enumerate(z)):t for z,t in a.to_dict().items() if z[j]==k})
 def sub(a,j,t):return sum((coef(a,j,i)*t**i for i in range(a.degrees()[j]+1)),o)
 def uni(a):return nmod_poly([int(a.to_dict().get((0,i,0,0),0)) for i in range(a.degrees()[1]+1)],p)
 m=(0 if star else (1+6*v)*I(2))%p;A=(2+2*v)%p;B=(2-2*v if star else 3+4*v)%p;a=(A-1)*I(2)%p;b=(B-1-m)*I(2)%p
 x=1-g;c=x-g*u;be=x-2*g*u;L=lambda z:(1+z*(-20+z*(90+z*(-140+70*z))))*I(70)
 l1=lambda z:z-I(2);l2=lambda z:z*z-z+I(6);l3=lambda z:z**3-3*I(2)*z*z+3*I(5)*z-I(20);KG=lambda z:1+12*l1(z)*l1(be)+180*l2(z)*l2(be)+2800*l3(z)*l3(be)
 la,lb,ka,kb=L(g*A),L(g*B),KG(g*A),KG(g*B);cl=a*kb-b*ka;ck=b*la-a*lb;D=la*kb-lb*ka;C=lambda t:cl*L(t)+ck*KG(t);k=(1+2*u-u*u)%p;H=(-2+u+4*u*u-u**3)%p;assert (2+3*u-12*u*u+4*u**3)%p==0 and k*H%p
 H4=-(s**3*I(3)-s*s-(A+B)*(s*s*I(2)-s)+A*B*(s-1))*I(-4*I(3)+2*(A+B)-2*A*B);D4=div(C(g*s)-D*H4,(s-A)*(s-B))
 rN=k*(X-c)*C(x)+(x-X)*C(c);rd=k*(x-c)
 ts=[1,1+u,1+2*u];vals=[H,H*k,0];lin=sum((v0*prod((X-t for j,t in enumerate(ts) if j!=i),start=one)*I(prod((t0-t for j,t in enumerate(ts) if j!=i))) for i,(v0,t0) in enumerate(zip(vals,ts))),o);a0,a1,a2=(int(coef(lin,0,j).to_dict().get((0,0,0,0),0)) for j in range(3));zz=1-X;ww=(3*H-a2*(1+k))*(zz-g)-k*g*(3*I(2)*a1+2*a2);vv=3*a0*(zz-g)*g*g+a1*(3*I(2)*zz*zz*g-3*zz*g*g)+a2*(zz**3-3*zz*zz*g);M3=div(ww*g*g*rd*C(X)-k*vv*rN,(X-x)*(X-c));assert M3.degrees()[0]==3
 F=lambda t:sub(rN,0,t)*(t-be)*L(t);sites=[g*A,g*B,g*s,x,c];V0=prod((sites[j]-t for i,t in enumerate(sites) for j in range(i+1,5)),start=one)
 def det(rows):
  n=len(rows);acc={0:one}
  for row in rows:
   tt={}
   for mask,h0 in acc.items():
    for i,z in enumerate(row):
     if mask>>i&1:continue
     h=mask|1<<i;tt[h]=tt.get(h,o)+(-1)**((mask>>(i+1)).bit_count())*z*h0
   acc=tt
  return acc[(1<<n)-1]
 rows=[];rhs=[]
 for i,t in enumerate(sites):
  ct=C(t) if i<3 else one;ft=F(t) if i<3 else ((rd if i==3 else x-c)*(t-be)*L(t))
  rows.append([ct,ct*t,ct*t*t,ct*t**3,ft]);rhs.append(-ct*t**4)
 d0=det(rows);coeff=[det([[rhs[j] if q==i else z for q,z in enumerate(row)] for j,row in enumerate(rows)]) for i in range(5)]
 pp=d0*X**4+sum((coeff[i]*X**i for i in range(4)),o);G5=prod((X-t for t in sites),start=one);Q3=div(C(X)*pp+coeff[4]*F(X),G5)
 qq=[coef(Q3,0,i) for i in range(4)];qc=qq[0].gcd(qq[1]).gcd(qq[2]).gcd(qq[3]);rr=qc;safe=g*D*ck*V0
 while (cc0:=rr.gcd(safe)).total_degree()>0:rr=div(rr,cc0)
 assert rr.total_degree()==0;Q3=div(Q3,qc);mm=[coef(M3,0,i) for i in range(4)];mc=mm[0].gcd(mm[1]).gcd(mm[2]).gcd(mm[3]);assert mc.total_degree()==0;M3=div(M3,mc)
 print('nongaus mark8 true source',p,v,u,star,D4.degrees(),Q3.degrees(),M3.degrees(),'content',qc.degrees(),mc.degrees(),flush=True)
 P=o
 for i,j,h,t,n,d in json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())['Star' if star else 'Arith']:P+=n*I(d)*(v if t else 1)*y**i*g**j*s**h
 S1=sub(Q3,0,g*y).resultant(P,3);S2=Q3.resultant(M3,0);z1=uni(S1.resultant(D4,2));z2=uni(S2.resultant(D4,2));gg=z1.gcd(z2)
 print('nongaus mark8 true diagonals',S1.degrees(),S2.degrees(),z1.degree(),z2.degree(),'gcd',gg.degree(),flush=True)
 gg0=gg
 for nm,z in [('g',g),('delta',D),('leading C',cl),('Gaussian mark',L(be))]:
  f=uni(z);nn=0
  while (hh:=gg.gcd(f)).degree()>0:nn+=hh.degree();gg=gg//hh
  if nn:print('independent diagonal guard',nm,nn,flush=True)
 assert gg.degree()==0 and z1.degree()==256 and z2.degree()==312
 print('GCDFINAL',gg.degree(),[(h.degree(),i) for h,i in gg.factor()[1]],flush=True)
if __name__=='__main__':
 for p in (15217,15263):
  vl=[v for v in range(p) if 2*v*v%p==1];us=[u for u in range(p) if (2+3*u-12*u*u+4*u**3)%p==0];assert len(vl)==2 and len(us)==3
  for v,u,st in product(vl,us,(True,False)):go(p,v,u,st)
