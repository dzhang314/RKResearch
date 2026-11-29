"""Genuine three-ordinary-node projector, reconstructed over Q(sqrt(2)) with explicit coefficient bounds."""
from pathlib import Path
import sys
sibling=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(sibling/'sdirk-eight-quadratic-pure-cubic-star-silent-fourth'))
from model import *
from math import factorial,gcd,lcm
from sympy import nextprime,sqrt_mod
from flint import fmpz_poly
from pathlib import Path

import importlib.util
def earlier():
 spec=importlib.util.spec_from_file_location('earlier_regular_projection',sibling/'sdirk-eight-quadratic-pure-cubic-arithmetic-six-seven/projection.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def integral(f):
 aa=f.to_dict();m=lcm(*(int(q.q) for q in aa.values()));a1={k:int(z.p)*(m//int(z.q)) for k,z in aa.items()};g0=gcd(*a1.values())
 return [{(k[0],k[1],k[2]):z//g0 for k,z in a1.items() if k[3]==j} for j in (0,1)]
def inner(f,h):
 m,n=f.degrees()[0],h.degrees()[0];aa,bb=integral(f);cc,dd=integral(h);l1=lambda u,v:sum(map(abs,u.values()))+2*sum(map(abs,v.values()))
 H=factorial(m+n)*l1(aa,bb)**n*l1(cc,dd)**m;tar=[m*h.degrees()[j]+n*f.degrees()[j] for j in (1,2)];qa=[0]*((tar[0]+1)*(tar[1]+1));qb=qa.copy();M0=1;pr=2**59+133;np=0
 while M0<=2*H:
  pr=int(nextprime(pr))
  if pr%8 not in (1,7):continue
  V=int(sqrt_mod(2,pr));C=nmod_mpoly_ctx.get(('u','s','t'),pr);rr=[]
  for v0 in (V,-V):
   pp=lambda a,b:C.from_dict({k:(a.get(k,0)+v0*b.get(k,0))%pr for k in a.keys()|b.keys()});z0,z1=pp(aa,bb),pp(cc,dd);assert z0.degrees()[0]==m and z1.degrees()[0]==n
   r=z0.resultant(z1,0);rr.append({k[1]*(tar[1]+1)+k[2]:int(v) for k,v in r.to_dict().items()})
  i2=pow(2,-1,pr);iv=pow(2*V,-1,pr);iM=pow(M0,-1,pr)
  for j in range(len(qa)):
   x,y=rr[0].get(j,0),rr[1].get(j,0);vp=(x+y)*i2%pr;vm=(x-y)*iv%pr;qa[j]+=M0*((vp-qa[j])*iM%pr);qb[j]+=M0*((vm-qb[j])*iM%pr)
  M0*=pr;np+=1
 zz={}
 for k,data in enumerate((qa,qb)):
  for j,x in enumerate(data):
   if x*2>M0:x-=M0
   if x:assert abs(x)<=H;zz[(0,j//(tar[1]+1),j%(tar[1]+1),k,0)]=x
 gg=gcd(*zz.values());print('original inner primitive root projector',m,n,'rectangular grade',tar,'height bits',H.bit_length(),'prime count',np,flush=True)
 return ctx.from_dict({k:R(x//gg) for k,x in zz.items()})
@lru_cache(None)
def three(front):
 A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom(front);ha=(A-1)/2;hb=(B-1-(0 if front=='star' else (1+3*v)/2))/2;at=lambda f,t0:ev(f,0,t0)
 fa=red(at(S,A)*at(L,A)*inv(ha)**2);fb=red(at(S,B)*at(L,B)*inv(hb)**2)
 R1=red(-dd**2*((B-y)*fa+(y-A)*fb)*inv(red(B-A)))
 K1=exact(red(F**2*L+S*R1),(y-A)*(y-B));k2=exact(red(St*K1-at(K1,g)*S),y-g)
 return k2
@lru_cache(None)
def atrio(rear):
 front='arithmetic';A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom(front);K2=three(front);at=lambda f,t0:ev(f,0,t0);Ft=at(F,g)
 if rear=='star':
  cn=g-1+y;dn=g-1-y;G=red((g-s)*at(S,cn)*Ft-(2-y*y)*(cn-s)*St*at(F,cn));P=exact(G,y-1);po=red(op(P,0,1)+y*op(P,0,3));pe=red(op(P,0,0)+y*op(P,0,2)+y*y*op(P,0,4))
  beta=exact(red(at(S,dn)*at(K2,cn)-at(S,cn)*at(K2,dn)),y);assert all(k[0]%2==0 for k in beta.to_dict());beta=ctx.from_dict({(k[0]//2,)+k[1:]:a for k,a in beta.to_dict().items()});pars=[po,pe,beta]
 else:
  cn=g-y;dn=g-2*y;G=red((g-s)*at(S,cn)*Ft-(1+2*y-y*y)*(cn-s)*St*at(F,cn));P=exact(G,y);Pdiff=exact(red(ev(P,0,2*y)-P),y);T=red((-2+y+4*y*y-y**3)*Pdiff-2*(3*y-2)*(g-s-2*y)*St*at(F,g-2*y))
  beta=exact(red(at(S,dn)*at(K2,cn)-at(S,cn)*at(K2,dn)),y);pars=[P,T,beta]
 prep=[('s-A',s-A),('s-B',s-B),('t-s',g-s),('t-A',g-A),('t-B',g-B),('S(t)',St),('H4(s)',H),('F2',F2),('T(t)',Ft)]
 for j,z in enumerate(pars):
  cuts=[]
  for lab,h in prep:
   z,e=polyred(z,red(h))
   if e:cuts.append((lab,e))
  power=2 if j==2 else 1
  assert cuts==[('s-A',power),('s-B',power)]
  pars[j]=z
 return pars,prep
@lru_cache(None)
def newplanes(rear):
 pars,prep=atrio(rear);out=[]
 for i,j in ((0,1),(0,2)):
  raw=inner(pars[i],pars[j]);cc=[]
  for lab,h in prep:
   raw,e=polyred(raw,red(h))
   if e:cc.append((lab,e))
  assert cc=={('star',1):[('t-s',1),('S(t)',1)],('star',2):[('S(t)',1)],('arithmetic',1):[('t-s',2),('S(t)',2)],('arithmetic',2):[('t-B',1),('S(t)',4)]}[rear,j]
  print('rear plane',rear,i,j,raw.degrees(),'source cuts',cc,flush=True);out.append(raw)
 return out
@lru_cache(None)
def study(rear):
 f,_,_=heads('arithmetic','total');pp=newplanes(rear);a,b=earlier().projected((f,pp[0]));c,d=earlier().projected((f,pp[1]))
 print('exact principal projected grades',rear,a.degree(),b.degree(),c.degree(),d.degree(),flush=True);nn=(a*a-2*b*b).gcd(c*c-2*d*d).gcd(a*d-b*c);nn=nn//nn.content();fc=nn.factor()[1];print('original arithmetic silent-4 full joint',rear,nn.degree(),[(z.degree(),j) for z,j in fc],flush=True)
 assert [(z.degree(),j) for z,j in fc]=={'star':[(6,2),(6,6),(12,6)],'arithmetic':[(22,1),(56,1),(60,1),(6,4),(6,20),(12,20),(2,30)]}[rear]
 assert (a.degree(),b.degree(),c.degree(),d.degree())=={'star':(548,548,932,932),'arithmetic':(1924,1924,2583,2583)}[rear]
 prod=fmpz_poly([1])
 for q,e in fc:prod*=q**e
 assert nn==prod or nn==-prod
 return (a,b,c,d),fc
if __name__=='__main__':
 for rear in ('star','arithmetic'):study(rear)
