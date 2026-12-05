#!/usr/bin/env python3
"""Guarded real scalar mesh and four literal late columns; no ordinary order claim."""
import sympy as S
from sympy.polys.matrices import DomainMatrix
from math import prod
import mpmath as mp
F=S.Rational
t,w=S.symbols('t w')
a,b,x,y,z,u,v=map(F,['19/35','1/5','15/43','127/491','7/10','5/18','4/5'])
R=t*t-F(3536820389871284313167,3836484173366544057934)*t+F(670298122439759853795,3836484173366544057934)
J=(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
Q=(27720*t**6-83160*t**5+93030*t**4-47460*t**3+10689*t*t-819*t+5)/27720
q=-2*a*J.subs(t,v)/(R.subs(t,v)*v*v)
assert q and S.Poly(R,t).gcd(S.Poly(J,t)).degree()==0
wp=S.Poly((J+q*R*t*t*(3*v-2*t)/(2*a*v)).subs(t,w),w).exquo(S.Poly(w-v,w)).monic()
assert wp.degree()==4 and wp.is_irreducible
wb=(F(8383013935,10**10),F(8383013937,10**10))
assert wp.eval(wb[0])*wp.eval(wb[1])<0 and wp.count_roots(*wb)==1
for _ in range(155):
    m=(wb[0]+wb[1])/2
    if wp.eval(m)*wp.eval(wb[0])>0:wb=(m,wb[1])
    else:wb=(wb[0],m)
K=S.QQ.algebraic_field((wp,w))
one,zero=K.one,K.zero
c=K.convert
P=lambda *a:S.Poly.from_dict({(i,):v for i,v in enumerate(a)},t,domain=K)
T=P(zero,one)
rp,jp=S.Poly(R,t,domain=K),S.Poly(J,t,domain=K)
p={0:zero,1:c(u),2:K.unit,3:c(v)}
def ev(f,x):
    a=zero
    for v in f.rep.to_list():a=a*x+v
    return a
rate={0:zero,**{i:-ev(jp,p[i])/(c(q)*ev(rp,p[i]))for i in (1,2,3)}}
r=[-one,-c(a),-2*c(a)*p[3]/3]
def lag(ids,vs):
    return sum(((prod((T-P(p[j])).mul_ground(one/(p[i]-p[j]))for j in ids if j!=i)).mul_ground(w)
                           for i,w in zip(ids,vs)),P(zero))
nv=[];sv=[]
for m,ids in ((3,[0]),(2,[3,0]),(1,[2,3,0])):
    x0=p[m]
    g=DomainMatrix([[p[j]**i for j in ids]for i in range(len(ids))],(len(ids),len(ids)),K)
    ys=[x0**(i+1)/(i+1)+r[i]*rate[m]for i in range(len(ids))]
    coeffs=[v[0]for v in g.inv().matmul(DomainMatrix([[v]for v in ys],(len(ys),1),K)).to_list()]
    dot=lambda k:sum((x*p[j]**k for x,j in zip(coeffs,ids)),zero)
    assert all(dot(k)==x0**(k+1)/(k+1)+r[k]*rate[m]for k in range(3))
    nv.append(sum((x*rate[j]for j,x in zip(ids,coeffs)),zero)/rate[m])
    sv.append((dot(3)-x0**4/4)/rate[m])
N,D=lag([3,2,1],nv),lag([3,2,1],sv)
assert N.degree()==D.degree()==2
pi=lag([0,1,2,3],[rate[i]for i in (0,1,2,3)])
Ip=sum(((T**(i+1)).mul_ground(pi.rep.nth(i)/(i+1))for i in range(4)),P(zero))
G=rp.mul_ground(c(q))*Ip-jp*(P(sum((pi.rep.nth(i)*r[i]for i in range(3)),zero))+D.mul_ground(pi.rep.nth(3))-N)
G=G.exquo(prod(T-P(p[i])for i in (1,2,3)))
assert G.degree()==4

mp.iv.dps=85
iv=mp.iv
def Qr(t):
    t=F(t);return iv.mpf(int(t.p))/int(t.q)
def intv(a,b):return iv.mpf([Qr(a).a,Qr(b).b])
def hor(cs,x):
    g=iv.mpf(0)
    for c in cs:g=g*x+c
    return g
def sgn(x):return 1 if x.a>0 else -1 if x.b<0 else 0
wi=intv(*wb)
gco=[hor([Qr(v)for v in f.to_list()],wi)for f in G.rep.to_list()]
def root_interval(fun,a,b,steps):
    ss=sgn(fun(Qr(a)))
    assert ss*sgn(fun(Qr(b)))==-1
    for _ in range(steps):
        m=(a+b)/2
        s=sgn(fun(Qr(m)))
        assert s
        if s==ss:a=m
        else:b=m
    return intv(a,b)
li=root_interval(lambda t:hor(gco,t),F(549767529,10**9),F(549767533,10**9),102)
assert sgn(hor([q*(4-j)for j,q in enumerate(gco[:-1])],li))
rI=lambda t:t*t-Qr(F(3536820389871284313167,3836484173366544057934))*t+Qr(F(670298122439759853795,3836484173366544057934))
jI=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
qI=lambda t:(27720*t**6-83160*t**5+93030*t**4-47460*t**3+10689*t*t-819*t+5)/27720
ns=[(1+sg*iv.sqrt(1-4*s))/2 for s in [(9-iv.sqrt(15))/66,(9+iv.sqrt(15))/66]for sg in [-1,1]]+[Qr(F(1,2))]
Fx=list(map(Qr,[b,x,y,z]))+[li,Qr(u),wi,Qr(v)]
H=[(f-1)*f*rI(f)**2*Qr(q)/(qI(f)*prod(f-x for x in Fx))for f in ns]
amp=1/sum(v/prod(f-g for j,g in enumerate(ns)if i!=j)for i,(v,f) in enumerate(zip(H,ns)))
assert sgn(amp)
hm=lambda t:amp*sum(v*prod((t-g)/(f-g)for j,g in enumerate(ns)if i!=j)for i,(v,f) in enumerate(zip(H,ns)))
Xm=[root_interval(hm,F(k,10000),F(l,10000),92)for k,l in [(881,882),(2674,2675),(6290,6291),(9089,9091)]]
Traw=[Qr(t)for t in (a,b,x,y,1,z)]+Xm+[li,Qr(u),wi,Qr(v),Qr(0)]
Hon=[1,2,3]+list(range(5,14))
check=[Qr(0),Qr(1),Qr(a)]+[Traw[i]for i in Hon]
assert all(sgn(t-s)for i,t in enumerate(check)for s in check[:i])
assert all(sgn(rI(Traw[i])) and sgn(jI(Traw[i]))for i in Hon)
dd=lambda i:prod(Traw[i]-Traw[j]for j in Hon if i!=j)
lam=[Qr(0)]*15;nu=[Qr(0)]*15
lam[-1]=Qr(F(1,42))
for i in Hon:
    t=Traw[i]
    lam[i]=-amp*rI(t)**2*Qr(q)/(jI(t)*dd(i))
    nu[i]=amp*rI(t)/dd(i)
assert lam[4]==nu[4]==0 and all(sgn(lam[i])for i in Hon)
rec=Traw[10:]
rho=[nu[i]/lam[i]for i in range(10,15)]
assert sgn(sum(v/prod(t-s for j,s in enumerate(rec)if j!=i)for i,(v,t) in enumerate(zip(rho,rec))))
print('Independent exact scalar/tail: four real middle roots, twelve nonzero honest masses, and nonzero five-receiver adjoint pivot.')
print('Literal w and l quartics certified in (.8383013935,.8383013937) and (.549767529,.549767533); helper mass is zero.')
