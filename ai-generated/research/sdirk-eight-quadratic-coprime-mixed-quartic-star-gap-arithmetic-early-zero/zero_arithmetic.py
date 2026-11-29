"""True zero fourth/fifth before standard shape construction: original arithmetic pair. Independent actual cofactor pegs."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-arithmetic-middle"))
from arithmetic import *
@lru_cache(None)
def fourth():
 A,B,H,C,L,Y,E,V,D0,e,z,et,zt=inputs();hh=scalar(H);assert op(hh,1,3)==1
 rd=lambda q:rv(rv(q)%hh);ex=lambda q,b:div(q,b)
 def dvy(q,b):
  qu,rem=divmod(q,b);assert not rd(rem) and rd(qu*b-q)==0;return rd(qu)
 def flip(q):
  ds={k[3] for k in q.to_dict()};assert len(ds)<=1;return rd(q*v/2) if ds=={1} else q
 Q=rd(ev(L,0,s)*C-ev(C,0,s)*L);ha=ev(H,1,A);hb=ev(H,1,B);ll=rd(((B-y)*ev(Q,0,A)*inv(ha)+(y-A)*ev(Q,0,B)*inv(hb))*inv(B-A));T=rd(z*ev(E,0,Y)*ll+(-e*ev(Q,0,Y)-z*ev(ll,0,Y))*E)
 pegs=[A,B,Y,g];Sx=[rd(ev(Q,0,i)) for i in pegs];mul=lambda xs:funprod(xs,rd);vd=mul([b-a for j,a in enumerate(pegs) for b in pegs[j+1:]]);mass=mul(Sx);node=mul([y-i for i in pegs]);base=rd(T*T*L);R0=O
 for j,(a,aa) in enumerate(zip(pegs,Sx)):
  js=[k for k in range(4) if k!=j];co=mul([pegs[k2]-pegs[k1] for i,k1 in enumerate(js) for k2 in js[i+1:]]);num=mul([Sx[k] for k in js]);b=rd((-1)**(3-j)*co*num*ev(base,0,a));R0=rd(R0-b*mul([y-pegs[k] for k in js]))
 W=dvy(rd(vd*mass*base+Q*R0),node);qb=dvy(Q,y-s);u=y;c=g-u;k=1+2*u-u*u;F=dvy(rd(ev(qb,0,c)*ev(T,0,g)-k*ev(qb,0,g)*ev(T,0,c)),u)
 return hh,Q,T,W,qb,F,rd,dvy
@lru_cache(None)
def fifth():
 A,B,H,C,L,Y,E,D,e,z0,TC,TL,FC,FL,S,T,bs=head();H0=z0;Q=rv(ev(L,0,Y)*C-ev(C,0,Y)*L);T=rv(ev(L,0,Y)*TC-ev(C,0,Y)*TL);pegs=[A,B,s,g];node=funprod([y-u for u in pegs],rv);sp=[ev(Q,0,j) for j in pegs];M0=funprod(sp,rv);V=funprod([b-a for j,a in enumerate(pegs) for b in pegs[j+1:]],rv);base=rv(T*T*L);rr=O
 for j,a in enumerate(pegs):
  idx=[k for k in range(4) if k!=j];sv=funprod([pegs[k2]-pegs[k1] for i,k1 in enumerate(idx) for k2 in idx[i+1:]],rv);num=funprod([sp[k] for k in idx],rv);rr=rv(rr-(-1)**(3-j)*sv*num*ev(base,0,a)*funprod([y-pegs[k] for k in idx],rv))
 w=div(rv(V*M0*base+Q*rr),node);qb=div(Q,y-Y);u=y;f=div(rv(ev(qb,0,g-u)*ev(T,0,g)-(1+2*u-u*u)*ev(qb,0,g)*ev(T,0,g-u)),u)
 def pure(q):
  cc={j[3] for j in q.to_dict()};assert len(cc)==1;return rv(q*v/2) if cc=={1} else q
 wg=[('sY',s-Y),('E(s)',ev(E,0,s)),('E(Y)',ev(E,0,Y)),('t+1',g+1),('tAB',ev(E,0,g)),('ts',g-s),('tY',g-Y),('H',H),('CY',ev(C,0,Y)),('LY',ev(L,0,Y)),('SaSb',rv(ev(Q,0,A)*ev(Q,0,B))),('Ss',ev(Q,0,s)),('St',ev(Q,0,g)),('lcT',op(T,0,2)),('gcdST',Q.resultant(T,0))]
 def strip(q):
  q=pure(q);h=O
  for j in range(q.degrees()[0]+1):h=h.gcd(op(q,0,j))
  paid=[]
  for a,k in h.factor()[1]:
   wh=next((l for l,g0 in wg if not rv(g0)%a),None)
   if wh:q=div(q,a**k);paid.append((wh,k,a.degrees()[1:3]))
  return scalar(q),paid
 w,cut=strip(w);print('ordinary true fifth-zero quartic source divisors',cut,flush=True);return H0,Q,T,w,qb,f,strip
@lru_cache(None)
def apr(i):
 if i==4:
  n,S,T,W,q,G,rd,di=fourth();A,B,H,C,L,Y,E,V,*_=inputs();gs=[('t+1',g+1),('E(t)',ev(E,0,g)),('t-s',g-s),('t-Y',g-Y),('E(s)',ev(E,0,s)),('E(Y)',ev(E,0,Y)),('s-Y',s-Y),('SaSb',ev(S,0,A)*ev(S,0,B)),('SY',ev(S,0,Y)),('St',ev(S,0,g)),('lcT',op(T,0,2)),('resST',S.resultant(T,0))]
 else:
  n,S,T,W,q,G,strip=fifth();rd=rv;di=div
 u=y;B=-2+u+4*u*u-u**3;d=g-2*u;c=g-u;tt=ev(T,0,g);qt=ev(q,0,g)
 V=rd(B*di(rd(ev(G,0,2*u)-G),u)-2*(3*u-2)*qt*ev(T,0,d));G=rd(G);vv=[rd(ev(W,0,c)),rd(ev(W,0,d)),V]
 def rational(a):
  w={j[3] for j in a.to_dict()};assert len(w)<=1;return rd(a*v/2) if w=={1} else a
 print('actual arithmetic zero-site gap and three proper tests',i,G.degrees()[:3],[w.degrees()[:3] for w in vv],flush=True);fs=[scalar(rational(rd(G.resultant(w,0)))) for w in vv]
 if i==4:
  rst=[ut(n.resultant(w,1)).numer() for w in fs];rst=[w//w.content() for w in rst];q=rst[0]
  for r in rst[1:]:q=q.gcd(r)
  print('exact zero-fourth arithmetic original terminal degrees',[(w.degree()) for w in rst],[(w.degree(),m) for w,m in q.factor()[1]],flush=True);return n,fs,rst,gs
 else:
  cs=[strip(a) for a in fs];print('zero-fifth proper arithmetic planes and true guard factors',[(q.degrees()[1:3],h) for q,h in cs],flush=True);fs=[q for q,_ in cs];rst=[proj(n,w,'arithZero5'+str(j)) for j,w in enumerate(fs)];q=rst[0]
  for r in rst[1:]:q=q.gcd(r)
  print('exact zero-fifth arithmetic original fourth degrees',[(w.degree()) for w in rst],[(w.degree(),m) for w,m in q.factor()[1]],flush=True);return n,fs,rst,[]
if __name__=='__main__':apr(int(os.environ.get('RK8_SITE','4')))
