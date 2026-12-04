"""Real construction; the six physical seed rows and all clocks are regenerated from elementary exact data."""
from seed import *
jetconstant=c
def sub(p,q):return add(p,q,-1)
def card(q):return q.coeffs()
c3=g.c[2];f3,f5=g.f[2],g.f[4]
def expressions(xx,gain0,detail=False):
 y16,h16,y6,y7=xx;h16=h16*100
 ys=[y16]+list(map(D,yold[1:]));hh=[h16]+[jetconstant(gain0*h)for h in Hbase[1:]]
 fs=[(pp(Ky.coeffs(),y)-h)/ast for y,h in zip(ys,hh)];pf=fit(ys,fs);p3=fit(ys,[y*h for y,h in zip(ys,hh)])
 dual=[[z,y*z,h,y*h,y*y*h]for z,y,h in zip(fs,ys,hh)]
 def coeff(q):
  v=lin(dual,[pp(prim(q),t)for t in ys]);return v[:2],v[2:]
 K=card(Ky);Ak,Bk=coeff(K);dd=sub(Ak,scale(Bk,ast));nn=sub(prim(K),mul(Bk,K));hn=sub(mul(Ak,K),scale(prim(K),ast))
 P5=hull(ys);us=[divmon(sub(nn,mul(pf,dd)),P5),divmon(sub([D(Z)]+hn,mul(p3,dd)),P5)]
 vs=[]
 for q in (pf,p3):
  a,b=coeff(q);vs.append(divmon(sub(sub(mul(prim(q),dd),mul(a,nn)),mul(b,hn)),P5))
 cubic=sub(mul(us[0],vs[1]),mul(us[1],vs[0]));eq=[pp(cubic,y6)]
 z6=pp(nn,y6)/pp(dd,y6);z7=pp(nn,y7)/pp(dd,y7);b=fit(ys,[pp(card(Ty),y)/f for y,f in zip(ys,fs)])
 k=z6*(z6-pp(pf,y6))/(pp(card(Ty),y6)-pp(b,y6)*z6);S=sub(scale(b,k),pf)
 marked=sub(add(mul(nn,nn),mul(mul(S,nn),dd)),scale(mul(card(Ty),mul(dd,dd)),k))
 rem6=divmon(marked,hull(ys+[y6]));eq.append(pp(rem6,y7))
 mu=-f5/pp(S,1-s);z3=f3/mu
 eq.append(mu*mu*(z3*z3+pp(S,1-c3)*z3-k*pp(card(Ty),1-c3)))
 terminal=[(O-y7,z7),(O-y6,z6)]+[(O-y,f)for y,f in zip(ys,fs)]
 pts=terminal+[(D(s),-pp(S,1-s))]
 mat=[[t**j*pp(card(B4),t)for j in range(4)]+[-z*t**j for j in range(4)]for t,z in pts]
 sol=lin(mat,[-pp(card(F3),t)for t,z in pts]);F=add(card(F3),mul(card(B4),sol[:4]));L=sol[4:]
 eq.append(mu*pp(F,c3)-f3*pp(L,c3))
 if detail:return terminal,fs,hh,mu,k,S,F,L,us,vs,dd,nn,hn,mat,sol[:4]
 return eq
def cal(vals,detail=False,der=True):
 xx=[D(z,[O if i==j else Z for j in range(4)]if der else None)for i,z in enumerate(vals)]
 eq=expressions(xx,gain,detail)
 if detail:return eq
 return M([[q.v]for q in eq]),M([dm(q)for q in eq])
cen=[A(z).mid()for z in ['.1875332180787697','-.15217080362430577','.010514614817275485','.24723934096342245']]
for _ in range(12):
 res,J=cal(cen);dx=sole(J,[v[0]for v in res.tolist()]);cen=[(t-v).mid()for t,v in zip(cen,dx)]
rad=A('1e-155');box=[z+A(0,rad)for z in cen];res,J=cal(cen);r,jb=cal(box);inv=J.inv();fixed=M([[int(i==j)for j in range(4)]for i in range(4)])-inv*jb
ee=max(abs(q[0]).upper()for q in (inv*res).tolist());lip=max(sum((abs(z).upper()for z in row),Z).upper()for row in fixed.tolist())
assert ee<rad and ee+lip*rad<rad
raw,_,_,mu0,k0,S0,F0,L0,*tail=cal(box,True,False)
mu,k=mu0.v,k0.v*mu0.v**2
poly=lambda q:P([t.v if isinstance(t,D)else t for t in q])
S=mu*pcompose(poly(S0),1-X);F=poly(F0);L=poly(L0)*(O/mu)
G=F*F+S*L*F-k*T0*L**2
lasts=[(t.v,z.v*mu)for t,z in raw]
Q,rrr=divmod(G,hull0([t for t,z in lasts]+[c3,s]))
assert Q.degree()==5
def isolate(p,v,r):
 a=A(str(v))-A(str(r));b=A(str(v))+A(str(r));sa=p(a)>0
 assert (sa and p(b)<0)or(p(a)<0 and p(b)>0)
 for i in range(700):
  m=(a+b)/2
  if 0 in p(m):break
  if (p(m)>0)==sa:a=m
  else:b=m
 return a.union(b)
from math import prod
Q3=poly(tail[-1])
def fp(t):
 return F3(t)+Q3(t)*prod((t-x for x in unused),start=O)
def direct(t):
 z=fp(t)/nz(L(t));return z*(z+S(t))-k*T0[8]*prod((t-x for x in rootsT),start=O)
ex=[isolate(direct,z,'1e-6')for z in (-.297959980,.200925780,.389959150,.783848860,.979860900)]
def rough(t,z=None):
 z=fp(t)/nz(L(t))if z is None else z
 nodes=[c3,s]+[y for y,v in lasts]+ex;part=[t-y for y in nodes if 0 not in t-y]
 assert len(part)==13
 Gp=G[14]*prod(part,start=O)
 return t,k*L(t)/nz(z*Gp),z
def measure(t):return t,(H_0(t)+O/nz(fp(t)))/nz(T0[8]*prod([t-y for y in rootsT if 0 not in t-y],start=O)),Z
roughs=[rough(x)for x in ex]
start=[measure(Z),(g.c[1],Z,g.f[1]),rough(c3,f3),(g.c[3],Z,g.f[3]),rough(s,f5),measure(s)]
suffix=[measure(t)for t in measured[2:]]+[rough(t,z)for t,z in lasts]
def ordered(pm=(0,1,2,3,4)):
 c,w,f=map(list,zip(*(start+[roughs[i]for i in pm]+suffix)));h=g.h[:6]+[Z]*14
 raw=[b*(Kphys(x)-Kphys(O)*z/f[-1])for x,b,z in zip(c,w,f)]
 for i in (0,5,11,12):raw[i]-=g.I(Kphys*divmod(M4,X-c[i])[0])/nz(M4.derivative()(c[i]))
 fac=w[18]*(1-c[18])**3/nz(6*raw[18]);r=[x*fac for x in raw]
 return c,w,f,h,r
