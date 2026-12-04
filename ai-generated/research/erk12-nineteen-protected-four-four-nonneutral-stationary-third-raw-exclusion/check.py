from pathlib import Path
import sys
from itertools import combinations, permutations, product
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K, roots, mod, alpha, beta, w, ev
from flint import nmod_poly as NP, fmpz
pr=5051;root=4190
assert fmpz(pr).is_prime() and mod.factor()[1] == [(mod,1)]
def fp(v):
 u=0
 for g in reversed(v.w.coeffs()):u=(u*root+int(g.numerator)*pow(int(g.denominator),-1,pr))%pr
 return u
assert fp(K(mod)) == 0
from polynomial import P0,ONE,ZERO,det4
from functools import lru_cache
def pp(v):return P0(v)
one=ONE
@lru_cache(maxsize=20000)
def small(c):return fp(c)
def pg(f,g):
 if not f:return g/g.c[-1] if g else ZERO
 if not g:return f/f.c[-1]
 if len(g)==1 or len(f)==1:return ONE
 try:
  ft=NP([small(c) for c in f.c],pr);gt=NP([small(c) for c in g.c],pr)
  if ft.degree()==f.degree() and gt.degree()==g.degree() and ft.gcd(gt).degree()==0:return ONE
 except (ValueError,ZeroDivisionError):pass
 return f.gcd(g)
class R:
 def __init__(s,v=0,d=None):
  if isinstance(v,R):s.n,s.d=v.n,v.d;return
  s.n=pp(v);s.d=one if d is None else pp(d)
  assert s.d
  if not s.n:s.d=ONE;return
  if d is None:return
  if len(s.d)>1:
   c=pg(s.n,s.d)
   if c.degree()>0:
    s.n,r=s.n.div(c);assert not r;s.d,r=s.d.div(c);assert not r
  lead=s.d.c[-1];s.n=s.n/lead;s.d=s.d/lead
 def __add__(a,b):
  b=R(b)
  if not a:return b
  if not b:return a
  if a.d==b.d:return R(a.n+b.n,a.d)
  return R(a.n*b.d+b.n*a.d,a.d*b.d)
 __radd__=__add__
 def __neg__(a):return make(-a.n,a.d)
 def __sub__(a,b):return a+(-R(b))
 def __rsub__(a,b):return R(b)-a
 def __mul__(a,b):
  b=R(b)
  if not a or not b:return R(0)
  return R(a.n*b.n,a.d*b.d)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=R(b);return R(a.n*b.d,a.d*b.n)
 def __rtruediv__(a,b):return R(b)/a
 def __pow__(a,n):return make(a.n**n,a.d**n)
 def __bool__(a):return bool(a.n)
def make(n,d):
 z=object.__new__(R);z.n=n;z.d=d;return z
def val(f,x):
 z=R()
 for y in f[::-1]:z=z*x+y
 return z
def add(f,g):return [(f[i] if i<len(f) else R())+(g[i] if i<len(g) else R()) for i in range(max(len(f),len(g)))]
def scale(f,b):return [z*b for z in f]
def mul(f,g):
 h=[R()]*(len(f)+len(g)-1)
 for i,v in enumerate(f):
  for j,w in enumerate(g):h[i+j]+=v*w
 return h
def lin(f,x):
 q=[R()]*(len(f)-1);q[-1]=f[-1]
 for i in range(len(q)-2,-1,-1):q[i]=f[i+1]+x*q[i+1]
 assert not f[0]+x*q[0]
 return q
def j0(f):return [R()]+[a/(j+1) for j,a in enumerate(f)]
def d(f):return [(j+1)*a for j,a in enumerate(f[1:])]
def interp(pts,vs):
 h=[]
 for i,u in enumerate(pts):
  D=[R(1)]
  for j,w in enumerate(pts):
   if i!=j:D=mul(D,[-w,R(1)])
  h=add(h,scale(D,vs[i]/val(D,u)))
 return h
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:] for r in M[1:]]) for i,v in enumerate(M[0])),R())
def qres(a,b):
 c,d,e=a;f,g,h=b
 return (e*f-c*h)**2-(e*g-d*h)*(d*f-c*g)
def res(f,g):
 m=len(f)-1;n=len(g)-1
 z=[[R()]*(m+n) for _ in range(m+n)]
 for i in range(n):z[i][i:i+m+1]=f[::-1]
 for i in range(m):z[n+i][i:i+n+1]=g[::-1]
 return det(z)
def cook(a,mu,case='first'):
 assert case in ('first','infinity')
 uu=R(pp([0,1]));t=a;v=R(1);sig=2*t; x=[R(),R(1)]
 pm=[R(1)]
 for z in mu:pm=mul(pm,[-z,R(1)])
 hh=[R(),R(),2/t**2,-1/t**3]
 m=val(pm,uu)/val(hh,uu) if case=='first' else -t**3
 p=scale(pm,1/m);H=add(p,scale(hh,R(-1)))
 if case=='first':D2=lin(H,uu)
 else:
  assert not H[-1];H.pop();D2=H
 D2=scale(D2,1/D2[-1]);D3=mul(D2,[-sig,R(1)])
 Rr=val(p,sig);P=val(p,a);Q=[c*t**i for i,c in enumerate(D2)]
 s=a/t;psi=-(4+Rr)/(3*Rr);q0=val(Q,R(2));b1=(-3*psi-2-val(d(Q),R(2))/q0)/q0
 u1=-v*val(Q,s)*(1/q0+(s-2)*b1)/(3*(2-s));asig=-R(4)/3
 Ns=[];qp=[];be=[];fs=[];hs=[]
 def hr(f):return interp(mu,[val(f,z)/val(D3,z) for z in mu])
 for i in range(4):
  n=[R()]*i+D3 if i<3 else [R()];b=R(int(i==3))
  q=interp([R(0),a,sig],[n[0]/p[0],(val(n,a)+b*u1)/(P-v),b*asig/Rr])
  f=j0(add(n,scale(mul(p,q),R(-1))))
  Ns.append(n);be.append(b);qp.append(q);fs.append(f);hs.append(hr(f))
 D=mul([R(),R(),R(1)],mul([-sig,R(1)],[-sig,R(1)]))
 T=j0(D);B=j0(T);ht=hr(T);hb=hr(B);Ta=val(T,a);Ba=val(B,a);d3a=val(D3,a)
 denominators=[]
 guards=[q0,m,H[-1],D3[-1],Rr,P,v-P,u1,d3a,*[val(D3,z) for z in mu]]
 def cuts(ds,extra=()):
  left=denominators.copy()
  for g in [*guards,*extra]:
   assert g.n and g.d
   if g.n.degree()>0:left.append(g.n)
   if g.d.degree()>0:left.append(g.d)
  if any(not z.n for z in ds):ds=[z for z in ds if z.n]
  assert ds
  c=ds[0].n
  for g in left:
   while c.degree()>0:
    h=pg(c,g)
    if h.degree()==0:break
    c,r=c.div(h);assert not r
  for f in ds[1:]:
   if c.degree()==0:break
   c=pg(c,f.n)
  print('admissible common-factor degree',c.degree(),flush=True);assert c.degree()==0
  return c
 # two canonical
 tab=[[val(f,z) for z in mu] for f in [B,fs[3]]]
 gamma=[tab[0][(i+1)%3]*tab[1][(i+2)%3]-tab[0][(i+2)%3]*tab[1][(i+1)%3] for i in range(3)]
 vv=[sum((v*val(F,z) for v,z in zip(gamma,mu)),R()) for F in fs[:3]]
 n=[g*val(d(pm),z)*val(D3,z) for z,g in zip(mu,gamma)]
 hull=interp(mu,[n[(i+1)%3]*n[(i+2)%3] for i in range(3)])
 def hval(h,s,t):return h[0]*t*t+h[1]*s*t+h[2]*s*s
 eq=[vv[1]**2-vv[0]*vv[2],hval(ht,vv[1],vv[0]),hval(hull,vv[1],vv[0]),qres(hull,ht)]
 print('CC',end=' ',flush=True);cuts(eq,gamma)
 # raw eighth
 L=(d3a*val(ht,a)-Ta)/P
 v2=(P-v)*Ta/(Ta+v*L);ratio=(Ta+v2*L)/(Ta+v*L);xi=d3a*val(ht,a)/Ta
 M=[val(n,a)+(v2-P)*val(q,a)+ratio*b*u1 for n,q,b in zip(Ns,qp,be)]
 pts=mu+[a];rp=[1/val(D3,z) for z in mu]+[xi/d3a]
 rr=[[val(f,z) for z in pts]+[-y] for f,y in zip(fs,M)]
 def clearrow(row):
  den=ONE
  for b in row:
   if len(b.d)>1:denominators.append(b.d)
   g=pg(den,b.d);q,r=den.div(g);assert not r;den=q*b.d
  out=[]
  for z in row:
   q,r=den.div(z.d);assert not r;out.append(q*z.n)
  return out
 polys=[clearrow(r) for r in rr]
 C=[R((-1)**i*det4([r[:i]+r[i+1:] for r in polys])) for i in range(5)]
 n=[]
 for i,u in enumerate(pts):
  g=C[i]/rp[i]
  for j,vv2 in enumerate(pts):
   if j!=i:g*=u-vv2
  n.append(g)
 eq=[]
 for i,j,k in combinations(range(4),3):
  eq.append(n[i]*n[j]*(pts[i]-pts[j])+n[j]*n[k]*(pts[j]-pts[k])+n[k]*n[i]*(pts[k]-pts[i]))
 print('R8',end=' ',flush=True);cuts(eq,[Ta+v*L,v2,ratio,xi,v2-v,v2-P])
 # raw ninth
 def aa(h):
  return lin(add(scale(p,val(h,a)),scale(h,-P)),a)
 dh=aa(hb);C=[add(scale(aa(h),Ba),scale(dh,-val(f,a))) for h,f in zip(hs,fs)]
 eq=[C[3],add(C[1],scale([R()]+C[0],R(-1))),add(C[2],scale([R(),R()]+C[0],R(-1)))]
 # h_T nonzero and degree <=2, reduce cubic/quartic against quadratic via pseudo elimination.
 def pr2(f,gg): # no rational-function divisions or gcds in high-degree coefficients
  lead=f[-1]
  while len(gg)>len(f):
   shift=len(gg)-len(f);top=gg[-1]
   gg=[lead*coef-(f[j-shift]*top if j>=shift else ZERO) for j,coef in enumerate(gg)][:-1]
  return qres(f,gg+[ZERO]*(3-len(gg)))
 fixed=clearrow(ht);bounds=[R(pr2(fixed,clearrow(f))) for f in eq]
 print('R9',end=' ',flush=True);cuts(bounds)
def conjugacy():
 actions=[]
 for swap,sa,sb in product((0,1),(1,-1),(1,-1)):
  x,y=(beta,alpha) if swap else (alpha,beta)
  wi=sa*x+2*sb*y
  assert not ev([K([a]) for a in mod.coeffs()],wi)
  images=[ev([K([a]) for a in r.w.coeffs()],wi) for r in roots]
  pi=tuple(roots.index(z) for z in images)
  assert sorted(pi)==list(range(5))
  actions.append(pi)
 assert len(set(actions))==8 and w==alpha+2*beta
 rep=[(0,1),(0,2),(0,4),(4,0)]
 assert {(s[i],s[j]) for s in actions for i,j in rep}==set(permutations(range(5),2))
 print('eight exact root permutations; four ordered-pair orbits exhaust all twenty',flush=True)
 return rep
if __name__=='__main__':
 for i,j in conjugacy():
  rr=[R(z) for z in roots]
  for mode in ('infinity','first'):
   print('fixed roots',i,j,'quadratic harmonic' if mode=='infinity' else 'cubic harmonic',flush=True)
   cook(rr[j],[z for ind,z in enumerate(rr) if ind not in (i,j)],mode)
