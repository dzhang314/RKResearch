"""Separate fourth/terminal height chart for a true zero response at a quiet fifth.
No inferred ordinary value at the fifth is used."""
from zero_fourth import *
@lru_cache(None)
def zero5():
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
 w,cw=strip(w);f,cf=strip(f);print('physical zero fifth true nodal quartic and second/end roots',w.degrees(),f.degrees(),cw,cf,flush=True)
 K=rv(ev(w,0,g-1+y));ff=rv(ev(f,0,1+y));p0,p1,p2,p3=[op(ff,0,j) for j in range(4)];a,b,c,d,ee=[op(K,0,j) for j in (4,3,2,1,0)]
 fs=[]
 for q in (p3*p0-p2*p1,p3*d-p1*b,p2*d-p0*b,a*p1*p1-c*p1*p3+ee*p3*p3,a*p0*p0-c*p0*p2+ee*p2*p2):
  val,cc=strip(rv(q));fs.append(val);print('true fifth-zero reflected parity original genuine cuts',val.degrees()[1:3],cc,flush=True)
 return H0,fs,wg
@lru_cache(None)
def nz5():
 h,fs,wg=zero5();Zs=[proj(h,q,'zero5ref'+str(i)) for i,q in enumerate(fs)];b=Zs[0]
 for c in Zs[1:]:b=b.gcd(c)
 print('physical zero fifth common fourth spectrum',[(z.degree(),k,str(z)[:70] if z.degree()<6 else '') for z,k in b.factor()[1]],flush=True);return b.factor()[1]
def z5rows(p):
 h,fs,_=zero5();rs=[proj(h,q,'zero5ref'+str(i)) for i,q in enumerate(fs)];g=rs[0]
 for q in rs[1:]:g=g.gcd(q)
 assert g.degree()==0;rr=[M([int(z) for z in q.coeffs()],p) for q in rs];assert rr[0].degree()==rs[0].degree()
 for j in range(1,80):
  z=sum((j**k*q for k,q in enumerate(rr[1:])),M([],p))%rr[0]
  if rr[0].gcd(z)==1:return [('CompleteZeroFifth',rr[0],z)]
 raise ValueError('modular height contact')
if __name__=='__main__':
 nz5()
 for p in (3001,65537):print('full fifth zero fourth-projector unit',p,len(z5rows(p)),flush=True)
