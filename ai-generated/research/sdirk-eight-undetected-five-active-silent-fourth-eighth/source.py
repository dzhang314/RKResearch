"""Original fixed-grade clock parents, fifth raw comparisons, and exact lower-branch factor compensation."""
from pathlib import Path
import sys,itertools
r=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(r/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed'))
from fifth_graph import *
from flint import nmod_mpoly_ctx,nmod_poly
def orig(fr):
 (ea,et,pa,pt,Q5,j,rs),(A,B,m,ha,hb,hs,d,ra,rt,ell,a1,b1)=geometry(fr);hy=Az(hs,4,yy);E=(yy-A)*(yy-B)*(yy-ss);C=rd(-j*hy+rs*E);F=rd(ea*hy-E*pa);G=rd(et*hy-E*pt);x=1-gg;c=x-gg*uu;a=gg*yy;e1=a+c+x;e2=rd(a*c+c*x+x*a);e3=rd(a*c*x);ms=[rd(iY/(k+4)-e1/(k+3)+e2/(k+2)-e3/(k+1)) for k in range(5)];m0,m1,m2,m3,m4=ms;det=rd(m0*m2-m1**2);k=rd(m1*m2-m0*m3);z=rd(m1*m3-m2**2);K=rd(det*m4+k*m3+z*m2)
 return C,F,G,K,(d,hs,det,k,z,j,rs,Q5,A,B,hy)
def mod(f,p,v,u):
 P=nmod_mpoly_ctx.get(('g','s','y'),p);cs={}
 for (i,j,k,a,s,y),q in f.to_dict().items():
  assert a==0;ky=(k,s,y);cs[ky]=(cs.get(ky,0)+int(q.p)*pow(int(q.q),-1,p)*pow(v,i,p)*pow(u,j,p))%p
 return P.from_dict(cs)
def un(f,slot=0):
 p=f.context().modulus();d=f.to_dict();return nmod_poly([d.get(tuple(i if j==slot else 0 for j in range(3)),0) for i in range(1+f.degrees()[slot])],p)
@lru_cache(None)
def models(fr):
 C,F,G,K,xx=orig(fr);d,hs,md,uk,uz,j,rs,Q,A,B,hy=xx;(_,_,_,_,_,_,_),(_,_,_,_,_,_,_,RA,RT,_,_,_)=geometry(fr);g1,g2=cz(d,4,1),cz(d,4,2)
 assert gcds(RA,RT)==1
 if fr=='star':
  assert rs==0 and j==rd((2*yy-3*ss+1)*cz(j,5,1)/2) and cz(j,5,1).degrees()[1:]==(0,0,0,0,0)
  a=rd(Az(F,4,(2*yy+1)/3));b=a;assert (a.degrees()[2],a.degrees()[5])==(4,6)
 else:
  H=rd(hy*invc(cz(hy,5,3)));ac=rd(C.resultant(F,4));bc=rd(C.resultant(G,4));assert [q.degrees()[5] for q in (ac,bc)]==[21,23]
  a=qmon(ac,rd(H**2),5);b=qmon(bc,rd(H**2),5);assert ac==rd(a*H**2) and bc==rd(b*H**2) and [q.degrees()[5] for q in (a,b)]==[15,17] and [q.degrees()[2] for q in (a,b)]==[12,12]
  print('original g,y fourth projections; before and after the double monic cubic compensation',[(q.degrees()[2],q.degrees()[5]) for q in (ac,bc,a,b)],flush=True)
 return C,F,G,K,d,hs,md,uk,uz,RA,RT,hy,g1,g2,a,b
def charts(fr,p,v,u):return tuple(mod(z,p,v,u) for z in models(fr))
