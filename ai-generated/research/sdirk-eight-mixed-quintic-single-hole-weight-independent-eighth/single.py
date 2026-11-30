"""Full actual shared hole in the late head: reduced shape, true fifth and undifferentiated nodal parents."""
from pathlib import Path
import sys,itertools
from functools import lru_cache
from flint import fmpq_poly
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-eighth-single-hole-diagonal-finite'))
from diagonals import geometry,red,at,coeff,lift,K,t,u,g,s,y,R,X,z,Q,L3,L4,zero,one,poly,div,monic,deg,mod,assignment,coeff_bounds,nmod_poly,I

def true_div(f,d):
 dc=K.from_dict({k:v*(-1)**k[0] for k,v in d.to_dict().items()});e=red(d*dc)
 assert not any(k[1] for k in e.to_dict())
 v,r=divmod(red(f*dc),e)
 if r:return None
 assert red(v*d)==f;return v

def try_factors(f,dgs):
 msg=[]
 for tag,d in dgs:
  n=0
  while True:
   h=true_div(f,d)
   if h is None:break
   n+=1;f=h
  if n:msg.append((tag,n))
 return f,msg
@lru_cache(None)
def raw(front):
 group,front0=geometry(front);A,B,m,ha,hb,H,D,ra,rt,L,_,_=map(lift,front0);EA,ET,PA,PT,Q5,J,cu=map(lift,group);a,b,q=g*A,g*B,g*s;x=1-g;c=x-g*u;k=red(1+2*u-u*u)
 e2=red((s-A)*(s-B));h=at(H,s,3);e3=red((y-A)*(y-B)*(y-s));ell,l3=poly(L4,X),poly(L3,X);phi=monic(red(at(ell,z)*l3-at(l3,z)*ell),X-z,6)
 def fit(U):return red((b-X)*div(at(U,a),ha)+(X-a)*div(at(U,b),hb))
 def shp(U):return div(red((b-a)*at(U,q)-h*at(fit(U),q)),red(g*e2))
 s0,s1=shp(ell),shp(phi);assert red(s0-(B-A)*D)==0;U=red(s0*phi-s1*ell);V=fit(U);assert not red(2800*I(U)+s0)
 labs=(('g',g),('sA',s-A),('sB',s-B),('h4',h),('headpivot',s0),('x-a',x-a),('x-b',x-b),('x-q',x-q));sites=(a,b,q,c,x);w=[]
 for i,e in enumerate(sites):
  rs=[v for j,v in enumerate(sites) if i!=j];a0=one*(-1)**(4-i)
  for f,t0 in itertools.combinations(rs,2):a0=red(a0*(t0-f))
  w.append(a0)
 vv=[at(V,e) for e in sites];Uend=at(U,x);ls=[at(ell,e) for e in sites];cs=[div(b-a,ha)*k*h*Uend,div(b-a,hb)*k*h*Uend,(b-a)*k*Uend,2*h*vv[-1],k*h*vv[-1]]
 Nraw=red(sum((red(q0*(e-z)*v0*l0*sc) for q0,e,v0,l0,sc in zip(w,sites,vv,ls,cs)),zero));N,paid=try_factors(Nraw,labs);print('true five-peg cofactor',front,deg(Nraw),paid,deg(N),flush=True)
 T=div(red(2*at(U,c)*vv[-1]-k*Uend*vv[-2]),g);q5=g*y
 def fifth(ep,pp):return div(red((b-a)*ep*at(U,q5)-(ep*at(H,y,3)-e3*pp)*at(V,q5)),red(g**2*e3*s0))
 fa,ft=[fifth(e,p) for e,p in ((EA,PA),(ET,PT))];FC=red((b-a)*at(U,q5)-at(H,y,3)*at(V,q5));fc,tags=try_factors(FC,(('g',g),('y-A',y-A),('y-B',y-B),('y-s',y-s),('headpivot',s0)));print('true cubic fifth',front,deg(fc),tags,flush=True)
 return fa,ft,fc,T,N,Q5,D

def un(f,p,i=0):
 ds=f.to_dict();assert all(all(j==i or a==0 for j,a in enumerate(k)) for k in ds);return nmod_poly([sum(int(a) for k,a in ds.items() if k[i]==n) for n in range(f.degrees()[i]+1)],p)

def bounds(FA,FT,TT,N,Q5,ar):
 def jr(f,h,idx,dg):
  def caps(P):return [max((sum(k[i] for i in dg) for k in P.to_dict() if k[idx]==j),default=-1000000) for j in range(P.degrees()[idx]+1)]
  return assignment(caps(f),caps(h))
 def rs(f,h,j):return [jr(f,h,j,(2,)),jr(f,h,j,(3,)),jr(f,h,j,(4,)),jr(f,h,j,(3,4))]
 a1,a2=rs(FA,TT,5),rs(FT,N,5);print('upper degree g,s,y,total before fifth',a1,a2)
 if not ar:return a1[:2],a2[:2]
 def cap(p,d):return [max(k[d] for k in p.to_dict() if k[4]==j) for j in range(p.degrees()[4]+1)]
 return tuple([assignment(cap(Q5,2),[a[0]]*(a[2]+1)),assignment(cap(Q5,3),[min(a[1],a[3]-j) for j in range(a[2]+1)])] for a in (a1,a2))

@lru_cache(None)
def inputs(front):
 FA,FT,FC,T,N,Q5,D=raw('star' if front.startswith('star') else 'arithmetic');ar=front=='arithmetic';
 if front=='starNoncubic':FA=at(FA,(3*s-1)/2,4);FT=FA
 elif front=='starCubic':
  dd,db=coeff(D,3,2),coeff(D,3,1);y1=red(-s*dd-db);FA=red(sum((red(coeff(FC,4,i)*y1**i*dd**(FC.degrees()[4]-i)) for i in range(FC.degrees()[4]+1)),zero));FA,pd=try_factors(FA,(('true fourth Legendre pivot',D),('true cubic fifth denominator',dd)));print('cubic original fifth deflations after true fifth substitution',pd,flush=True);FT=FA
 print('true parent degrees',front,*[deg(w) for w in (FA,FT,T,N,Q5)],flush=True);caps=bounds(FA,FT,T,N,Q5,ar);print('outer original degree caps',caps,flush=True);return ar,FA,FT,T,N,Q5,caps