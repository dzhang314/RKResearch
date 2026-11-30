"""All rank-loss shapes on the arithmetic head inherit the weight-independent quiet-eighth comparison on a true quadratic."""
from pathlib import Path
from sympy import sqrt_mod
from functools import lru_cache
from rk8_rank_compact import *
from flint import nmod_mpoly_ctx,nmod_poly
@lru_cache(None)
def rankP():
 Q,F,G,h,hs,J,D,A,B,C,L,tc,tl=geometry0();w=red(C*tl-L*tc)
 for n in (A,B,s0):w=lin(w,0,n)
 p=lin(red(w-sub(w,0,Y)),0,Y);assert p.degrees()[0]==2
 return p
@lru_cache(None)
def primary():
 a,b,h=original();out=[]
 for z in (b,h):
  x,y=proj2(a,z);p=x*x-2*y*y;out.append(p//p.content())
 g=out[0].gcd(out[1]);assert [z.degree() for z in out]==[790,608] and [(f.degree(),m) for f,m in g.factor()[1]]==[(8,1),(16,1),(72,1),(84,1),(144,1)]
 print('two exact rational primary terminal degrees and all original common factors',790,608,'324 = 8+16+72+84+144',flush=True);return out,g
@lru_cache(None)
def exactthird():
 Q,*_=geometry0();P=rankP();A=sub(P,0,t0);B=sub(P.derivative(0),0,t0);C=coef(P,0,2);U=red((1-2*X+X*X)*A-2*X*B+2*X*X*C);phi=X**3-4*X*X-X+2
 G=syl(phi,U,red,coef,0);H=syl(Q,G,red,coef,1)
 assert [q.degrees()[:4] for q in (U,G,H)]==[(2,2,4,5),(0,6,12,15),(0,0,36,54)]
 print('exact original gap norm and true fifth norm degrees',U.degrees(),G.degrees(),H.degrees(),flush=True);return U,G,H
def modrows(p,v):
 Q,F,G,*_=geometry0();P=rankP();pa,pb,ph=original();R=nmod_mpoly_ctx.get(('u','Y','s','t'),p);u,Y,s,t=R.gens()
 def r(z):
  d={}
  for (i,j,k,l,vv),q in z.to_dict().items():
   key=(i,j,k,l);d[key]=(d.get(key,0)+int(q.p)*pow(int(q.q),-1,p)*pow(v,vv,p))%p
  return R.from_dict(d)
 p0=r(sub(P,0,t0));p1=r(sub(P.derivative(0),0,t0));p2=r(coef(P,0,2));h=(1-2*u+u*u)*p0-2*u*p1+2*u*u*p2
 gp=(u**3-4*u*u-u+2).resultant(h,0);q=r(Q);gg=q.resultant(gp,1);a=r(pa);res=a.resultant(gg,2);assert (h,gp,gg)==tuple(r(z) for z in exactthird()) and a.degrees()[2:4]==(11,18) and gg.degrees()[2:4]==(36,54);z=nmod_poly([int(res.to_dict().get((0,0,0,i),0)) for i in range(res.degrees()[3]+1)],p)
 print('corrected rankless-polynomial true gap, fifth norm and fourth terminal parent',p,v,h.degrees(),gp.degrees(),gg.degrees(),z.degree(),flush=True);return z
def check():
 local();_,G=primary();out={}
 for p in (65537,65521):
  v=int(sqrt_mod(2,p));nr=nmod_poly([int(c) for c in G.coeffs()],p);assert nr.degree()==324
  for sign in (1,-1):
   z=modrows(p,sign*v);assert z.degree()==1218
   g=z.gcd(nr);assert g==1;out[p,sign]=(nr,z%nr)
   print('true cubic-gap rank-loss terminal unit for original literal',p,sign,g.degree(),flush=True)
 return out
if __name__=='__main__':check()
