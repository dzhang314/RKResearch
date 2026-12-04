from tableau import box2,newMid
from certificate import g,leg,A,M,O,Z,T0,T7,H_0,H_1,a5
from math import prod,comb
# Use simultaneous native ball-matrix solves for all first derivatives.
class D:
 __slots__=('v','d')
 def __init__(a,value,ds=None):a.v=value;a.d=ds
 def __neg__(a):return D(-a.v,None if a.d is None else [-x for x in a.d])
 def __add__(a,b):
  if not isinstance(b,D):return D(a.v+b,a.d)
  if a.d is None:return D(a.v+b.v,b.d)
  if b.d is None:return D(a.v+b.v,a.d)
  return D(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
 __radd__=__add__
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,D):return D(a.v*b,None if a.d is None else [x*b for x in a.d])
  if a.d is None:return b*a.v
  if b.d is None:return a*b.v
  return D(a.v*b.v,[a.v*y+b.v*x for x,y in zip(a.d,b.d)])
 __rmul__=__mul__
 def inv(a):
  z=O/g.nz(a.v);return D(z,None if a.d is None else [-z*z*d for d in a.d])
 def __truediv__(a,b):return a*(b.inv()if isinstance(b,D)else O/b)
 def __rtruediv__(a,b):return a.inv()*b
 def sqrt(a):
  z=a.v.sqrt();g.nz(z);return D(z,None if a.d is None else [t/(2*z)for t in a.d])
 def __pow__(a,j):
  q=D(O)
  for i in range(j):q=q*a
  return q
NV=32
def dm(v):return v.d if v.d is not None else [Z]*NV
def c(v):return v if isinstance(v,D)else D(v)
def lin(a,b):
 a=[[c(z)for z in row]for row in a];b=[c(z)for z in b]
 vals=M([[z.v for z in row]for row in a]);vv=[z[0]for z in vals.solve(M([[z.v]for z in b])).tolist()]
 if all(z.d is None for z in b) and all(z.d is None for row in a for z in row):return [D(z)for z in vv]
 rhs=[dm(v-sum((z*u for z,u in zip(row,vv)),D(Z)))for row,v in zip(a,b)]
 ds=vals.solve(M(rhs)).tolist();return [D(v,d)for v,d in zip(vv,ds)]
def pp(p,z):
 z=c(z);u=D(Z)
 for v in p[::-1]:u=u*z+v
 return u
def add(p,q,fac=1):
 n=max(len(p),len(q));return [(p[j]if j<len(p)else D(Z))+(q[j]*fac if j<len(q)else D(Z))for j in range(n)]
def mul(p,q):
 a=[D(Z)]*(len(p)+len(q)-1)
 for i,u in enumerate(p):
  for j,v in enumerate(q):a[i+j]=a[i+j]+u*v
 return a
def scale(p,t):return [t*v for v in p]
def prime(p):return [v*j for j,v in enumerate(p)if j]
def prim(p):return [D(Z)]+[v/(j+1)for j,v in enumerate(p)]
def integral(p):return sum((v/(j+1)for j,v in enumerate(p)),D(Z))
def hull(xs):
 q=[D(O)]
 for x in xs:q=mul(q,[-x,D(O)])
 return q
def divmon(p,q):
 v=p.copy();h=[D(Z)]*max(0,len(p)-len(q)+1)
 for i in reversed(range(len(h))):
  a=v[i+len(q)-1];h[i]=a
  for j,t in enumerate(q):v[i+j]=v[i+j]-a*t
 return h
def fit(x,r):
 return lin([[t**j for j in range(len(x))]for t in x],r)
def cross(x,y):return [x[(j+1)%3]*y[(j+2)%3]-x[(j+2)%3]*y[(j+1)%3]for j in range(3)]
def dot(x,y):return sum((a*b for a,b in zip(x,y)),D(Z))
leg0=[list(p.coeffs())for p in leg];tt0,tt7=map(lambda p:list(p.coeffs()),(T0,T7));hc0,hc7=map(lambda p:list(p.coeffs()),(H_0,H_1))
s,u=g.s,g.g.u;oldc0=g.g.c[:5];oldfs=g.f[:5];oldw=g.g.w[:5]
def inlet(k,z,f9):
 a=15120*k-49;b=-15120*k*u-7560*k+98*u;cc=-162000*k*k+7560*k*u-49*u*u;ad=(b*b-4*a*cc).sqrt()
 roots=[(-b+ad)/(2*a),(-b-ad)/(2*a)];ff=[]
 for t in roots:
  v=-(-4500*k*t+2250*k+420*t**3-420*t*t*u-420*t*t+420*t*u+91*t-91*u)/(30*(-900*k*t*t+900*k*t-180*k+84*t**4-84*t**3*u-126*t**3+126*t*t*u+56*t*t-56*t*u-7*t+7*u))
  al=(v+t-O/2)/(t*(t-1));eta=[w/(xp-t)for w,xp in zip(oldw,oldc0)];ff.append(dot(eta,oldfs)/(al+sum(eta,D(Z))))
 return [D(s*(1-u)),D(s),s*roots[0],s*roots[1],s*z],[D(oldfs[2]),D(oldfs[4]),*ff,f9]
def calc(values,perm=tuple(range(8)),with_d=True):
 xx=[D(z,[O if i==j else Z for j in range(32)]if with_d else None)for i,z in enumerate(values)]
 x1,x2,z1,z2,k,lam=xx[:6];lc=xx[6:10];a0,a1,de,th=xx[10:14]
 rr=xx[14:20];tri=xx[20:23];pc=xx[23:26];mid=xx[26:29];ko,zo,f9=xx[29:32];xr,fr=inlet(ko,zo,f9)
 R=hull(xr);p=fit(xr,fr);T=add(tt0,scale(tt7,th));H0=add(hc0,scale(hc7,th));S1=fit(xr,[pp(T,t)/z for t,z in zip(xr,fr)]);S=add(scale(S1,k),p,-1)
 polyX=[D(Z),D(O)];XX=[D(-s),D(O)];ps=[mul(R,polyX),add(scale(R,-s*pp(p,Z)/pp(R,Z)),mul(p,XX),-1),scale(mul(mul(p,XX),polyX),-1)];qs=[[D(Z)],XX,mul(XX,polyX)]
 def anchor(q):
  ab=lin([[pp(leg0[j],t)for j in(6,7)]for t in(Z,s)],[-pp(q,t)for t in(Z,s)]);return add(add(q,scale(leg0[6],ab[0])),scale(leg0[7],ab[1]))
 UA=[anchor(prim(q))for q in ps];D8=anchor(add(leg0[8],scale(leg0[5],a5*th)))
 UB=[fit(xr,[-pp(q,x)/z for x,z in zip(xr,fr)])for q in UA];V8=fit(xr,[-pp(D8,x)/z for x,z in zip(xr,fr)]);bg=[v[-1]for v in UB]
 Mnodes=[D(Z),D(s),rr[0],rr[3]];M4=hull(Mnodes);T4=divmon(T,M4);ft=de*pp(R,O)+pp(p,O)
 K=add(mul([a0,a1],[D(-O),D(O)]),[de*sum(lc,D(Z))]);F=add(mul(p,lc),mul(R,K));G=add(add(mul(F,F),mul(mul(S,lc),F)),mul(T,mul(lc,lc)),-k)
 rez=[ft*(ft+pp(S,O))-k*pp(T,O)]
 for j in(1,2,4,5): rez.append(pp(F,rr[j])*pp(H0,rr[j])+O)
 es=[];ovs=[]
 for x,z in((x1,z1),(x2,z2)):
  rez.append(pp(F,x)-pp(lc,x)*z);rez.append(z*(z+pp(S,x))-k*pp(T,x))
  es.append([pp(a,x)+z*pp(b,x)for a,b in zip(ps,qs)])
  JJ=pp(D8,x)+z*pp(V8,x)
  ovs.append([pp(a,x)+z*pp(b,x)+lam*JJ*ga for a,b,ga in zip(UA,UB,bg)])
 rez+=cross(es[0],ovs[0])[1:];rez+=[dot(cross(es[0],es[1]),ovs[1])]
 uf=(ft+pp(S,O))/pp(M4,O);topE=F[7]*uf-k*T[8]*lc[3];topQ=F[7]+(S[4]-uf)*lc[3]
 rez.append(lam*D8[8]*topQ-(lam*V8[4]+O)*topE)
 rez.extend(pp(T,q)for q in rr)
 def hr(t,z):return pp(T4,t)-pp(T4,O)*z/ft
 cols=[]
 for t in tri:
  ll,ff=pp(lc,t),pp(F,t);rez.append(ff*(ff+pp(S,t)*ll)-k*pp(T,t)*ll*ll)
  yy=1-t;pv=yy*pp(pc,yy);rez.append(pv-hr(t,ff/ll))
  inte=yy*yy*pp([v/(j+2)for j,v in enumerate(pc)],yy);cols.append([pv,yy*pv,inte])
 rez.append(dot(cross(cols[0],cols[1]),cols[2]))
 rez.extend(pp(G,t)for t in mid)
 def rough(t,z=None):
  fval=pp(F,t)/pp(lc,t)if z is None else z
  mass=k*pp(lc,t)**2/(pp(F,t)*pp(prime(G),t))
  return (t,fval,mass,hr(t,fval))
 def measured(t):
  mass=(pp(H0,t)+O/pp(F,t))/pp(prime(T),t);li=divmon(M4,[-t,D(O)])
  return (t,D(Z),mass,hr(t,D(Z))-integral(mul(T4,li))/(pp(prime(M4),t)*mass))
 old=[measured(Mnodes[0]),rough(xr[0],fr[0]),rough(xr[1],fr[1]),measured(Mnodes[1])]+[rough(t,z)for t,z in zip(xr[2:],fr[2:])]
 pool=[measured(t)for t in Mnodes[2:]]+[rough(t)for t in mid+tri]
 sites=old+[rough(x1,z1),rough(x2,z2)]+[pool[j]for j in perm]+[rough(D(O),ft)]
 V=[[t**j for j in range(8)]+[z*t**j for j in range(4)]+[topE*t**8+topQ*z*t**4]for t,z,m,h in sites];coords=[lin(V[:13],[D(O)if i==j else D(Z)for i in range(13)])for j in (11,12)];card=[[dot(v,q)for v in V]for q in coords]
 phi=[[m*(1-t)**j for t,z,m,h in sites[-8:]]for j in range(5)]+[[m*z for t,z,m,h in sites[-8:]],[m*h for t,z,m,h in sites[-8:]],[m*h*(1-t)for t,z,m,h in sites[-8:]]]
 outputs=[lin(phi,[sum((m*(1-t)**(j+1)*vj/(j+1)for (t,z,m,h),vj in zip(sites,v)),D(Z))for j in range(5)]+[D(Z)]*3)for v in card]
 rez+=[outputs[0][0],outputs[1][0],outputs[1][1]]
 assert len(rez)==32
 return M([[v.v]for v in rez]),M([dm(v)for v in rez])
anchor=box2+newMid+[g.g.k,g.g.rthird,g.f[8]]
