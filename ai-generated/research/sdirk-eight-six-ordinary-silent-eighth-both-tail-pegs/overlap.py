"""Original entire fifth cross and two required singleton barycentric reads, both tail locations already early."""
from pathlib import Path
import sys,itertools
ROOT=Path(__file__).resolve().parent;R=ROOT.parent
sys.path.insert(0,str(R/'sdirk-eight-silent-eighth-no-early-fifth-repeat'))
from physical import *
def modrr(P,p,v,u):
 cs=[0]*(P.degrees()[3]+1)
 for (i,j,k,l,s,y),a in P.to_dict().items():
  assert k==s==y==0;cs[l]+=int(a.p)*pow(int(a.q),-1,p)*pow(v,i,p)*pow(u,j,p)
 return nmod_poly(cs,p)
@lru_cache(None)
def initial(fr,x,c):
 chart,o=geometry(fr);ea,et,pa,pt,Q,j,rs=chart;A,B,m,ha,hb,H,d,ra,rt,ell,a1,b1=o
 assert gcds(ra,rt)==1 and rd(d*Q)==rd(pa*et-pt*ea)
 t=(A,B)[x] if x<2 else ((A,B)[c]+uu if c<2 else rr);U=1+t;pe=[A,B,t if x==2 else (t-uu if c==2 else rr),t if x==3 else (t-uu if c==3 else rr)]
 s,y=pe[2:];q=Az(Az(Q,4,s),5,y);P=rd(sum(cz(q,2,i)*U**(4-i) for i in range(5)))
 assert P.degrees()[3]==(6 if min(x,c)>=2 else 2)
 return P,t,pe,(ea,et,pa,pt,H,d)
def primary(fr,x,c,p,v,u,F,W,pe,g):
 A,B,s,y=pe;Z=W.gen();eval0=lambda q:val(mod(q,p,v,u),W,g,s,y)[0];ea,et,pa,pt,h4,d=map(eval0,initial(fr,x,c)[3]);E3=(y-A)*(y-B)*(y-s);hy=H4(y,A,B);assert not d.is_zero() and not(ea.is_zero() and et.is_zero())
 e0=ea if not ea.is_zero() else et;h5=hy-E3*(pa/ea if not ea.is_zero() else pt/et);assert ea*(h5-hy)+E3*pa==et*(h5-hy)+E3*pt==F(0)
 m=F(0) if fr=='star' else F(1+6*v)/2;hs=[(A-1)/2,(B-1-m)/2,h4,h5];N=W.one()
 for e in pe:N*=Z-g*e
 m0,m1,m2,m3=[I(Z**j*N) for j in range(4)];k=m0*m2-m1*m1;assert not k.is_zero()
 D=N*(Z**2+(m1*m2-m0*m3)/k*Z+(m1*m3-m2*m2)/k);assert I(D).is_zero() and I(Z*D).is_zero()
 i,j=[i for i in range(4) if i not in (x,c)];a,b=[hs[q]*I(D//(Z-g*pe[q])) for q in (i,j)];assert a!=b
 return d*e0*k*(a-b)
def run(fr,x,c,p,v,u,pol=None,visit=None):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p;P,t,pe,cv=initial(fr,x,c);h=modrr(P,p,v,u) if pol is None else pol;deg=P.degrees()[3];assert h.degree()==deg and h.gcd(h.derivative())==1
 hmon=h/h.leading_coefficient();K=fq_default_ctx(p,1);V=fq_default_poly_ctx(K);rec=[]
 for f,e in factors(hmon):
  assert e==1;F,W,ip,z=extend(K,V,V(list(map(int,f.coeffs()))));get=lambda a:W(list(map(int,modrr(a,p,v,u).coeffs())))(z);tt=get(t);U=1+tt;nodes=list(map(get,pe));guard=U
  for a,b in itertools.combinations(nodes,2):guard*=a-b
  assert not guard.is_zero();assert nodes[x]==tt and nodes[c]==tt-u;score=(visit or primary)(fr,x,c,p,v,u,F,W,nodes,1/U);unit=guard*score;assert not unit.is_zero();rec.append((f,int(unit.norm())))
 print('actual newly introduced fifth and two matched ordinary endpoints',fr,x+2,c+2,p,v,u,'complete original ordinal degree',deg,flush=True);return hmon,rec
