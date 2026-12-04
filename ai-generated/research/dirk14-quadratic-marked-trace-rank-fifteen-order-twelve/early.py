from geometry import *
from functools import lru_cache
ps,qs=g.ps,g.qs
@lru_cache(None)
def jj(n):return [leg[n](Z),leg[n](s)]
B0=M([[jj(j)[i]for j in (6,7)]for i in range(2)])
def anchored(q):
 a,b=sole(B0,[-q(Z),-q(s)]);return q+a*leg[6]+b*leg[7]
UA=[anchored(u.integral())for u in ps];D8=anchored(leg[8])
def fit_f0(q):return P(sole(g.vand(g.xr,5),[-q(x)/nz(g.f[i])for x,i in zip(g.xr,g.ids)]))
UB=[fit_f0(q)for q in UA];V8=fit_f0(D8);bg=[q[4]for q in UB]
M4=g.hull([Z,s,rr[1],rr[4]]);rtOther=[2,3,5,7]
nvar=13
class Jet:
 def __init__(self,v,dx=None):self.v=v;self.d=[Z]*nvar if dx is None else dx
 def __add__(a,b):
  if not isinstance(b,Jet):return Jet(a.v+b,a.d)
  return Jet(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
 __radd__=__add__
 def __neg__(a):return Jet(-a.v,[-x for x in a.d])
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return (-a)+b
 def __mul__(a,b):
  if not isinstance(b,Jet):return Jet(a.v*b,[z*b for z in a.d])
  return Jet(a.v*b.v,[a.v*y+b.v*x for x,y in zip(a.d,b.d)])
 __rmul__=__mul__
def evalP(p,x):
 q=Jet(Z)
 for cf in reversed(p.coeffs() if isinstance(p,P)else p):q=q*x+cf
 return q
def cr(x,y):return [x[(j+1)%3]*y[(j+2)%3]-x[(j+2)%3]*y[(j+1)%3]for j in range(3)]
def dd(x,y):return sum((u*v for u,v in zip(x,y)),Jet(Z))
def system(vals):
 xs=[Jet(zz,[O if i==j else Z for j in range(nvar)])for i,zz in enumerate(vals)]
 x1,x2,z1,z2,k,lam,*coef=xs;ls=coef[:4];a0,a1,de=coef[4:]
 ft=de*R(O)+p(O);St=k*S1(O)-p(O)
 def ev(xp):
  ll=evalP(ls,xp);f=ll*evalP(p,xp)+evalP(R,xp)*((a0+a1*xp)*(xp-1)+de*sum(ls,Jet(Z)))
  return ll,f
 rez=[ft*(ft+St)-k*T0(O)]
 for i in rtOther:rez.append(ev(rr[i])[1]+O/h0[i])
 es=[];os=[]
 for xp,zp in [(x1,z1),(x2,z2)]:
  ll,ff=ev(xp);rez.append(ff-ll*zp)
  rez.append(zp*(zp+k*evalP(S1,xp)-evalP(p,xp))-k*evalP(T0,xp))
  e=[evalP(q,xp)+zp*evalP(t,xp)for q,t in zip(ps,qs)]
  j=evalP(D8,xp)+zp*evalP(V8,xp)
  out=[evalP(q,xp)+zp*evalP(t,xp)+lam*j*v for q,t,v in zip(UA,UB,bg)]
  es.append(e);os.append(out)
 zz=cr(es[0],os[0]);rez+=zz[1:]+[dd(cr(es[0],es[1]),os[1])]
 f7=ls[3]*p[4]+a1;uv=(ft+St)*(O/M4(O))
 topE=f7*uv-k*T0[8]*ls[3];topQ=f7+(k*S1[4]-p[4]-uv)*ls[3]
 rez.append(lam*D8[8]*topQ-(lam*V8[4]+O)*topE)
 assert len(rez)==13
 return M([[r.v]for r in rez]),M([r.d for r in rez])
C0=[.8515533759702139,.8019870404564051,-.014488598728735045,-.016080150332320985,-3.3904393370536705e-05,-1.7593423262251043e-05,-23815.389028974492,90738.2139941087,-113115.55403101668,46165.930798056186,68519.10627966597,-84886.059251811,2.245066860448199]
cen=[A(str(z)).mid()for z in C0]
for j in range(6):
 r,d=system(cen);dx=sole(d,[z[0]for z in r.tolist()]);cen=[(v-u).mid()for v,u in zip(cen,dx)]
rad=A('1e-82');box=[a+A(0,rad)for a in cen];r,d=system(cen);_,db=system(box);iv=d.inv();fixed=M([[int(i==j)for j in range(13)]for i in range(13)])-iv*db
eta=max(abs(z[0]).upper()for z in (iv*r).tolist());lip=max(sum((abs(z).upper()for z in row),Z).upper()for row in fixed.tolist())
assert eta<A('2.2e-96') and lip<A('4e-66') and eta+lip*rad<rad
assert A('-4.301e-40')<d.det()<A('-4.300e-40')
print('13-variable polynomial contraction: radius 1e-82, displacement <2.2e-96, Lipschitz <4e-66; determinant in (-4.301,-4.300)e-40')
x1,x2,z1,z2,k,lamb,*newcoef=box
assert A('.85155337596')<x1<A('.85155337598') and A('.80198704045')<x2<A('.80198704047')
print('first two new rough clocks in (.85155337596,.85155337598) and (.80198704045,.80198704047)')
