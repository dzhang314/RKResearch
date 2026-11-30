from original import *
import sympy as sy
G=sy.Symbol('g');rt=sy.sqrt(2)
def sym(q):
 return sy.Poly(sum((sy.Rational(int(z.p),int(z.q))*G**j*(rt/2)**t for (i,h,j,k,t),z in q.to_dict().items()),sy.S.Zero),G,extension=rt)
def back(q):
 d={}
 for (j,),z in q.terms():
  a,b=sy.expand(z).as_coeff_Add();y=sy.expand(z).coeff(rt);x=sy.expand(z-y*rt);assert x.is_Rational and y.is_Rational
  for t,z in enumerate((x,2*y)):
   if z:d[(0,0,j,0,t)]=Rat(int(z.p),int(z.q))
 return C.from_dict(d)
def top(q,idx):
 d=q.to_dict();return C.from_dict({tuple(h if k!=idx else 0 for k,h in enumerate(m)):z for m,z in d.items() if m[idx]==q.degrees()[idx]})
def qmod(z,p,v0):
 d={}
 for (i,h,j,k,t),a in z.to_dict().items():
  assert h==i==0;m=(j,k);d[m]=(d.get(m,0)+int(a.p)*pow(int(a.q),-1,p)*(v0 if t else 1))%p
 return nmod_mpoly_ctx.get(('g','s'),p).from_dict(d)
def uni(q):
 d=q.to_dict();return nmod_poly([int(d.get((i,0),0)) for i in range(q.degrees()[0]+1)],q.context().modulus())
@lru_cache(None)
def remove(fr):
 Z=lift(fr);S,E,na,nb,vv=orig(fr);L=sym(top(S,3)).gcd(sym(top(E,3)));ls=L.factor_list()[1];print('leading-gcd split',fr,[(x.degree(),n,str(x.as_expr())[:135]) for x,n in ls],flush=True);small=dict(vv);sC=[]
 for nm in ['g','H','xA','xB','sing','quart']:
  z=small[nm];sC.append((nm,z))
 for j,(l,k) in enumerate(ls):sC.append(('infty'+str(j),back(l)))
 out=[];H=Z
 for nm,F in sC:
  n=0
  while True:
   try:q=div(H,F)
   except AssertionError:break
   H=q;n+=1
  if n:out.append((nm,primitive(F),n))
 print('exact original diagonal saturation',fr,H.degrees(),[(nm,z.degrees()[2],n) for nm,z,n in out],flush=True)
 assert [(nm,f.degrees()[2],n) for nm,f,n in out]==[('g',1,46 if fr else 34),('sing',21,4),('quart',4,8),('infty1',3,4 if fr else 2)]
 assert H.degrees()[2]==(297 if fr else 315)
 return primitive(H),out
