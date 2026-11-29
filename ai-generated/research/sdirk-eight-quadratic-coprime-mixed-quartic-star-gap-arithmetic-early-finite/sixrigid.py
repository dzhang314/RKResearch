"""True ambiguity of the physical sixth: h₆ agrees with the cubic through the four prior genuine responses."""
from infinity import *
@lru_cache(None)
def sm():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();V=rv(E*(y-s));F=rv(V*(y-Y));hh=ev(H,1,y);pp=rv(e*ev(V,0,Y));pn=rv(pp*hh+(-z-e*ev(hh,0,Y))*V)
 G=div(rv(pp*D*S-pn*T),F)
 guards=[('H',H),('Es',ev(E,0,s)),('EY',ev(E,0,Y)),('sY',s-Y),('St',ev(S,0,g)),('Tt',ev(T,0,g)),('T2',op(T,0,2)),('B0',bs[0]),('B1',bs[1]),('FC',FC),('z',z),('e',e),('t+1',g+1),('tAB',ev(E,0,g)),('ts',g-s),('tY',g-Y),('resST',S.resultant(T,0))]
 def strip(p):
  cs=[op(p,0,i) for i in range(p.degrees()[0]+1)];h=O
  for q in cs:h=h.gcd(q)
  paid=[]
  for lab,g0 in guards:
   z0=h.gcd(g0)
   while sum(z0.degrees())>0:
    h=div(h,z0);p=div(p,z0);paid.append((lab,z0.degrees()[1:3]));z0=h.gcd(g0)
  return scalar(p),paid
 G,mask=strip(G);assert G.degrees()[0]==1;gs=[*guards,('M₁',op(G,0,1))]
 guards.append(('M₁',op(G,0,1)))
 Q,F6=G,sixth();U,uu=strip(rv(Q.resultant(F6,0)));print('true M linear, guards and true sixth chronological plane',Q.degrees()[:3],mask,U.degrees()[1:3],uu,flush=True);return Q,U,strip
@lru_cache(None)
def wp(i):
 q,U,strip=sm();w=early(i)[1];z,b=strip(rv(q.resultant(w,0)));print('true least sixth and ordinal plane',i,z.degrees()[1:3],b,flush=True);return z
if __name__=='__main__':
 i=int(os.environ.get('RK8_SITE','5'));q,u,strip=sm();z=wp(i);q0=proj(u,z,'arithCubicSix'+str(i));print('exact true cubic-sixth fourth spectrum',i,q0.degree(),[(n.degree(),k) for n,k in q0.factor()[1]],flush=True)
