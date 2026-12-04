from pathlib import Path
import sys
from itertools import combinations,permutations
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K,roots,monic
import elliptic as E
from elliptic import R,ZERO,init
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
def cook(a,mu):
 ps=monic(mu)
 pmx=ZERO
 for z in ps[::-1]:pmx=pmx*E.T+E.P(z)
 A=E.T**3+pmx;b0=E.P(ps[0]);B0=b0+E.T*E.P(ps[1]);init(B0**2+4*b0*A)
 t=R(E.T);sig=2*t;y=R(E.B(0,1));zz=2*R(b0)*t/(y-R(B0));a=R(a);mu=[R(z) for z in mu]
 hh=[R(),R(),2/t**2,-1/t**3]
 pm=[R(z) for z in ps];m=val(pm,t);p=scale(pm,1/m);v=val(hh,a)
 D2=mul([-t,R(1)],[-zz,R(1)]);D3=mul(D2,[-sig,R(1)])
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
 guards=[t,sig-a,zz,zz-sig,zz-t,m,Rr,P,v,v-P,u1,d3a,*[val(D3,z) for z in mu]]
 def cuts(ds,extra=[]):
  ds=[f for f in ds if f];assert ds
  # Every listed numerator and every denominator factor here individually
  # differs from zero at an admissible physical point (not merely its norm).
  gs=[];seen=set()
  def keep(v):
   if v.cnst():assert v;return
   key=(str(v.a.q),str(v.b.q))
   if key in seen and any(g.same(v) for g in gs): return
   seen.add(key);gs.append(v)
  for u in [*guards,*extra]:assert u;keep(u.n)
  for w in [*guards,*extra,*ds]:
   for k in w.d:keep(E.guards[k])
  e=[u.n for u in ds];h=e[0].norm()
  assert h;initial=h.deg();ex_count=0
  def strip(f,g):
   while f.deg()>0:
    d=f.gcd(g)
    if d.deg()==0:break
    f=f.div(d)
   return f
  def veto(h,ff):
   if h.deg()==0:return
   assert h.q.degree()==h.deg()
   z=h.q
   for f in ff:z=z.gcd(f.q)
   # Full rank of the generators modulo the monic candidate after reduction
   # certifies unit ideal in the characteristic-zero finite algebra.
   if z.degree()!=0:print('survivor degrees',z.degree(),[(k.degree(),n) for k,n in z.factor()[1]],flush=True)
   assert z.degree()==0
  for g in gs:
   k=h.gcd(g.norm())
   if k.deg()==0:continue
   h=strip(h,k)
   # On norm(g)=0, the guard g0+g1*y must remain NONzero.
   # Both vanish if g1=0; otherwise keep y=+g0/g1, not the bad conjugate.
   k=strip(k,g.b);k=strip(k,g.a)
   if k.deg()==0:continue
   for gg in gs:
    if k.deg()==0:break
    k=strip(k,gg.a*g.b+gg.b*g.a)
   if k.deg()>0:ex_count+=1;veto(k,[z.a*g.b+z.b*g.a for z in e])
  if h.deg()>0:
   ff=[]
   for z in e[1:]:
    ff.append(z.norm());ff.append(e[0].a*z.b-e[0].b*z.a)
   veto(h,ff)
  print('initial norm degree',initial,'regular',h.deg(),'nonempty exceptional conjugate fibres checked',ex_count,flush=True)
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
 C=[(-1)**i*det([r[:i]+r[i+1:] for r in rr]) for i in range(5)]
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
 def pr2(f,g): # common finite root => quadratic resultant after pseudo-remainder
  leading=f[-1];gg=g[:]
  while len(gg)>len(f):
   test=gg[-1];gg=add(scale(gg,leading),scale([R()]*(len(gg)-len(f))+f,-test))[:-1]
  return qres(f,gg+[R()]*(3-len(gg)))
 bounds=[pr2(ht,f) for f in eq]
 print('R9',end=' ',flush=True);cuts(bounds)
if __name__=='__main__':
 # These are the exact field orbits verified in the third-raw exclusion.
 for i,j in ((0,1),(0,2),(0,4),(4,0)):
  print('ordered fixed roots',i,j,flush=True)
  cook(roots[j],[z for k,z in enumerate(roots) if k not in (i,j)])
