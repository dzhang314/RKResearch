from pathlib import Path
import importlib.util
base=Path(__file__).resolve().parents[1]
p=base/'erk12-nineteen-protected-four-four-nonneutral-stationary-ninth-commutator'/'check.py'
sp=importlib.util.spec_from_file_location('early',p);early=importlib.util.module_from_spec(sp);sp.loader.exec_module(early)
setup,cut,val,det,plus,E,roots=early.setup,early.cut,early.val,early.det,early.plus,early.E,early.roots
mn,scale,mult=early.mn,early.scale,early.mult
from flint import nmod_poly
def res2(h,g):
 # Universal determinant for degree <=2 and nominal d, with no leading division.
 c,b,a=h;d=len(g)-1
 if d<0:return c*0
 s=[a*0+2,-b];ac=a*c
 for k in range(2,d+1):s.append(-b*s[-1]-ac*s[-2])
 r=0
 for i in range(d+1):
  r+=g[i]**2*a**(d-i)*c**i
  for j in range(i+1,d+1):r+=g[i]*g[j]*c**i*a**(d-j)*s[j-i]
 return r
def cardinal(pts):
 rr=[]
 for i,x in enumerate(pts):
  pol=mn([w for j,w in enumerate(pts) if j!=i]);v=val(pol,x);rr.append([f.div(v) for f in pol])
 return rr
def interp(cs,zs):
 r=[]
 for q,w in zip(cs,zs):r=plus(r,scale(q,w))
 return r
def tenth(H,x):
 # coefficients in the candidate parameter ring; construct the y-polynomial
 # obtained by taking a fixed-size resultant of two quadratics in the possible tenth abscissa.
 J,K=[],[]
 for j in range(4):
  f0,f1,f2,b=[g[j] if j<len(g) else 0 for g in H];J.append([b]);K.append([f2-x*f1,-(f1-x*f0)])
 def sy(f):
  v=f[-1];out=[v]
  for c in f[-2:0:-1]:v=plus(c,[0]+v);out.insert(0,v)
  return out
 h=sy(J);g=sy(K)
 c,b,a=h;f,e,d=g
 sub=lambda a,b:plus(a,scale(b,-1))
 n=sub(mult(a,f),mult(c,d));r=sub(mult(a,e),mult(b,d));s=sub(mult(b,f),mult(c,e))
 return sub(mult(n,n),mult(r,s))
def geth(ie,ia,kind):
 ee,aa=roots[ie],roots[ia];ms=[z for j,z in enumerate(roots) if j not in (ie,ia)];t,sig,D2,D,T1,B,Fs,gg,unused=setup(aa,ee,ms,kind)
 assert kind in ('repeat','double');x=E.ZERO;mu=list(map(E.P,ms));a=E.P(aa);e=E.P(ee);pts=mu+[a];pm=mn(mu)
 mm=[val(D2,r)*(r-x) for r in mu];co=[mm[(i+1)%3]*mm[(i+2)%3] for i in range(3)]
 dh=interp(cardinal(mu),[k*val(T1,r) for k,r in zip(co,mu)]);dh=(dh+[E.ZERO]*3)[:3]
 ks=[m*val(T1,a) for m in co]+[val(dh,a)]
 H=[interp(cardinal(pts),[k*val(f,r) for r,k in zip(pts,ks)]) for f in [*Fs,B]]
 gg.extend([val(pm,x),val(D2,x),x-a,val(dh,a)])
 early=res2(dh,(H[3]+[E.ZERO]*4)[:4]);print('raw resultant',early.deg(),flush=True)
 assert early
 for u in gg:
  assert u;early=cut(early,u)
 return x,early,dh,H,Fs,B,pts,gg
def go(ie,ia,kind):
 x,h,dh,H,Fs,B,pts,gg=geth(ie,ia,kind)
 assert h.deg()=={'repeat':8,'double':13}[kind]
 assert h.q.degree()==h.deg()
 qs=lambda p:[z.q%h.q for z in p]
 dd=qs(dh);assert h.q.gcd(dd[2]).degree()==0;hh=list(map(qs,H));xx=x.q%h.q
 l1=plus(hh[1],scale(hh[0],-xx));l2=plus(hh[2],scale(hh[0],-xx**2));bb=hh[3]
 g=h.q
 for f in [l1,l2,plus(l1,bb),plus(l2,bb)]:g=g.gcd(res2(dd,f))
 print('after cubic joins',g.degree(),flush=True)
 ce=tenth(hh,xx)
 ca=g
 for f in [ce,plus(ce,bb),plus(ce,l1),plus(ce,l2),plus(plus(ce,bb),l2)]:
  ca=ca.gcd(res2(dd,f))
 be=val(B,E.P(roots[ie])).q;he=g.gcd(be)
 assert not he.degree() and not ca.degree()
 print('candidate',ie,ia,kind,h.deg(),'quadratic leading coefficient a unit; honest/canonical both excluded',flush=True)
if __name__=='__main__':
 for i,j in ((0,1),(0,2),(0,4),(4,0)):
  from harmonic import check
  check(i,j)
  for k in ('repeat','double'):go(i,j,k)
