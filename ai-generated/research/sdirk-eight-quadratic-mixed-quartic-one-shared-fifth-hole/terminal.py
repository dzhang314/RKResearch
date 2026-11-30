from origin import *
from flint import nmod_mpoly_ctx
@lru_cache(None)
def originals(fr):
 (a,b,Q,F,H),g,aux=rows(fr);P=syl(Q,F,red,coef,2);U=syl(a,Q,red,coef,2);R=syl(a,b,red,coef,2)
 h=sub(g,4,-v0);ng=red(h*g)
 for _ in range(2):
  x,r=divmod(red(h*R),ng);assert not r and red(x*g)==R;R=x
 assert [z.degrees()[1:4] for z in [P,U,R,H]]==[(10,0,20),(12 if fr=='star' else 13,0,20),(15,0,16),(18,0,39)]
 print('proper original fifth/terminal planes, only actual L4(Y)^2 removed',fr,[z.degrees()[1:4] for z in (P,U,R,H)],flush=True);return P,U,R,H
def mod(p,v,fr):
 R=nmod_mpoly_ctx.get(('Y','t'),p)
 def reduce(z):
  d={}
  for (x,y,s,t,k),w in z.to_dict().items():
   assert not (x or s);m=(y,t);d[m]=(d.get(m,0)+int(w.p)*pow(int(w.q),-1,p)*pow(v,k,p))%p
  h=R.from_dict(d);assert h.degrees()==(z.degrees()[1],z.degrees()[3]);return h
 P,U,R0,H=map(reduce,originals(fr))
 def hres(a,b):
  z=a.resultant(b,0);d=z.to_dict();assert all(not i for i,j in d);return M([int(d.get((0,k),0)) for k in range(z.degrees()[1]+1)],p)
 B=hres(P,R0);X=hres(P,H);Y=hres(U,H);assert B.degree()==460 and X.gcd(Y)==1
 B=B/B.leading_coefficient();n=next(i for i in range(10) if B.gcd(X+i*Y)==1);h=(X+n*Y)%B;assert B.gcd(h)==1
 print('full-degree original fourth/height pair and two genuine amplitude closure projectors',fr,p,v,B.degree(),X.degree(),Y.degree(),n,flush=True);return B,h
if __name__=='__main__':
 for p,v in ((65537,4080),(65521,362)):
  for k in (v,-v):
   for fr in ('star','arithmetic'):mod(p,k,fr)
