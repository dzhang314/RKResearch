"""Original arithmetic rank-loss equations once the true fourth is nonzero. Fifth stage cut and rank loss need no other stage ratio."""
import sys,os
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction'))
from star_basis import *
cc=fmpq_mpoly_ctx.get(('X','Y','s','t','v'));X,Y,s0,t0,v0=cc.gens();zz=cc.constant(0);ii=cc.constant(1);rr=v0*v0-2
red=lambda z:z%rr
def cv(q,stage=False):
 d=q.to_dict();assert all(not b for i,j,k,a,b in d);return red(cc.from_dict({(i if stage else 0,0 if stage else i,j,k,a):c for (i,j,k,a,b),c in d.items() if c}))
def coef(z,i,d):return cc.from_dict({tuple(a if j!=i else 0 for j,a in enumerate(k)):v for k,v in z.to_dict().items() if k[i]==d})
def sub(z,i,h):a=[X,Y,s0,t0,v0];a[i]=h;return red(z.compose(*a))
def inv0(z):
 assert z.degrees()[:4]==(0,0,0,0);c=sub(z,4,-v0);p=red(z*c);assert len(p.to_dict())==1 and p!=0;return c/p.to_dict()[(0,0,0,0,0)]
def lin(z,i,h):
 vv=[X,Y,s0,t0,v0][i];cs=[coef(z,i,k) for k in range(z.degrees()[i]+1)];w,q=zz,zz
 for k in range(len(cs)-1,0,-1):w=red(w*h+cs[k]);q+=w*vv**(k-1)
 assert not red(w*h+cs[0]) and not red(z-q*(vv-h));return red(q)
@lru_cache(None)
def geometry0():
 dg,gg=geometry('arithmetic');Aa,Bb,m,ha0,hb0,H0,*_=map(src,gg);G=g+1;hom=lambda a:rv(sum((op(src(a),2,i)*G**(4-i) for i in range(5)),O));Q=cv(hom(dg[4]));J=cv(src(dg[5]));rho=cv(src(dg[6]));A,B,ha,hb=map(cv,(Aa,Bb,ha0,hb0));H=cv(ev(H0,1,y),True);hs=sub(H,0,s0);E=red((X-A)*(X-B));E3=red(sub(E,0,Y)*(Y-s0));h=red(J*sub(H,0,Y)-rho*E3);U=t0+1;C=X**3-3*U*X*X/2+3*U**2*X/5-U**3/20;L=X**4-2*U*X**3+9*U*U*X*X/7-2*U**3*X/7+U**4/70;D=red(hs*sub(E,0,s0));qs=[];ts=[]
 def ell(z):return red(((B-X)*sub(z,0,A)*inv0(ha)+(X-A)*sub(z,0,B)*inv0(hb))*inv0(B-A))
 for P in (C,L):
  el=ell(P);T=red(D*el+E*(sub(P,0,s0)-hs*sub(el,0,s0)));F=red(J*D*sub(P,0,Y)-h*sub(T,0,Y));
  for a in (A,B,s0):F=lin(F,1,a)
  assert not red(E3*F-(J*D*sub(P,0,Y)-h*sub(T,0,Y)));qs.append(F);ts.append(T)
 print('generic rank-loss true Q,FC,FL; h5,shape coefficient grades (Y,s,t)',[z.degrees()[1:4] for z in (Q,*qs,h,*ts)],flush=True);return Q,*qs,h,hs,J,D,A,B,C,L,*ts
if __name__=='__main__':geometry0()
