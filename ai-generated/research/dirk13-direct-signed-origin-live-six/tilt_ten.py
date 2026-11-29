#!/usr/bin/env python3
"""Exact rational contraction capsule for a literal tilted ten-stage low bank."""
from math import prod
from fractions import Fraction as F
from extension import (I,ib,K,zero,M0,M1,Ra,Sa,R,x,one,factors,ss,hh,ground,
                       cardinal,rat,imom)
from replay import X,U as UL,sp,radauE6,radauAch,u,v,t,H,ht,A,beta,dirty,sqrt31

# Exact low fourth-row squaring identity over Q(sqrt(6),sqrt(31)).
Ms=[M0,M1,[None,R.zero,R.zero,R.zero,R.zero,R.one]]
rho=radauAch/radauE6
Xs=factors(ss)
O=[R.zero,R.zero,R.zero]
B=[-x*Xs*Ra,R.zero,R.zero]
for j in (0,1,3):
    vj=ss[j]; hj=hh[(0,1,3).index(j)]; L=cardinal(ss,j)
    for k in range(3):
        G=sum((ground(a/vj)*(Ms[k][m+2]-x*Ms[k][m+1]) for m,a in enumerate(L)),R.zero)
        O[k]+=hj*G
        B[k]-=x*hj*G*factors([z for z in ss if z!=vj])
O[0]-=Sa-x*Ra
O[2]-=rho
D=[sum((ground(a)*mk[m+1] for (m,),a in Xs.items()),R.zero) for mk in Ms]
q,p,r=O
A2=r*B[1]-p*B[2]
A1=r*(B[0]+D[1])-q*B[2]-p*D[2]
A0=r*D[0]-q*D[2]
assert A2.degree()==10 and r.degree()==0 and not r.is_zero
assert A1**2==4*A2*A0
assert A2==A2.LC*x**4*(x-one)**4*(x+(one+sqrt31)/rat(10))**2
print("Fourth-row square removed by exact discriminant-zero identity and guarded factors.")

class AD:
    def __init__(self,x,ds=None):
        if isinstance(x,AD): self.x,self.ds=x.x,x.ds
        else:
            self.x=I(x)
            self.ds=tuple(I(z) for z in (ds if ds is not None else [0]*4))
    def __add__(self,z):
        z=AD(z);return AD(self.x+z.x,[a+b for a,b in zip(self.ds,z.ds)])
    __radd__=__add__
    def __neg__(self):
        return AD(-self.x,[-z for z in self.ds])
    def __sub__(self,z):return self+-AD(z)
    def __rsub__(self,z):return AD(z)+-self
    def __mul__(self,z):
        z=AD(z);return AD(self.x*z.x,[a*z.x+self.x*b for a,b in zip(self.ds,z.ds)])
    __rmul__=__mul__
    def __truediv__(self,z):
        z=AD(z)
        assert z.x.sign()
        return AD(self.x/z.x,[(a*z.x-self.x*b)/(z.x*z.x) for a,b in zip(self.ds,z.ds)])
    def __rtruediv__(self,z):return AD(z)/self
    def __pow__(self,k):
        assert k>=0
        r=AD(1)
        for _ in range(k):r*=self
        return r
J=lambda n:sp.jacobi(n,1,1,2*X-1)
def fc(p):return [F(c) for c in reversed(p.as_poly(X).all_coeffs())]
def fromring(p):return [p.get((i,),zero) for i in range(p.degree()+1)]
def mul(p,q):
    v=[0 for _ in range(len(p)+len(q)-1)]
    for j,a in enumerate(p):
        for k,b in enumerate(q):v[j+k]+=a*b
    return v
def vand(nodes,ys):
    n=len(nodes);v=[0 for _ in nodes]
    for i,x in enumerate(nodes):
        w=[ys[i]]
        for j,z in enumerate(nodes):
            if j!=i:
                gap=x-z
                w=mul(w,[-z/gap,1/gap])
        for j,c in enumerate(w):v[j]+=c
    return v
def val(f,x):
    y=0
    for c in reversed(f):y=y*x+c
    return y
def add(p,q):
    v=[0 for _ in range(max(len(p),len(q)))]
    for i,c in enumerate(p):v[i]+=c
    for i,c in enumerate(q):v[i]+=c
    return v
def hull(nodes):
    y=[1]
    for x in nodes:y=mul(y,[-x,1])
    return y
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def structure(vr,vk):
    return (list(map(vk,[u,v,t])),list(map(vk,[H[0],H[1],ht])),
        list(map(vr,fc(UL))),[0]+list(map(vr,fc(F(80,21)*J(6)))),
        [0]+list(map(vr,fc(F(13,3)*J(5)))),
        [list(map(vk,fromring(z))) for z in M0[1:]],
        list(map(vk,fromring(Ra))),list(map(vk,fromring(Sa))),
        vk(radauE6),vk(radauAch))
def model(xs,ctx,details=False):
    a=xs[0]; z0,h0,L,T0,T1,Ms,R,S,ee,ss=ctx
    z=[*z0,*xs[1:5]]; x=[a*o for o in z]
    hq=vand(z[:5],[*h0,*xs[5:]])
    hv=[val(hq,w) for w in z]
    g=[1/(hv[i]*prod(z[i]-z[j] for j in range(7) if j!=i)) for i in range(7)]
    la=val(L,a);qbase0=-val(T0,a)/la;qbase1=-val(T1,a)/la
    q0=[val(T0,c)+qbase0*val(L,c) for c in x]
    q1=[val(T1,c)+qbase1*val(L,c) for c in x]
    C=[gr*c for gr,c in zip(g,x)]
    gam=-dot(C,q0)/dot(C,q1)
    qg=[f+gam*v for f,v in zip(q0,q1)]
    qconst=qbase0+gam*qbase1
    alpha=(4*qconst+vr_const(ctx,280,3)+56*gam)/49
    endpoint=prod(z)*dot(g,qg)/qconst
    ps=vand([0,*z[:3]],[endpoint,*[w*val(L,c)/h for w,c,h in zip(z[:3],x[:3],hv[:3])]])
    v=[val(L,c)-h*val(ps,w)/w for c,h,w in zip(x,hv,z)]
    lam=ee/la;nu=ss/la
    def moments(i):
        t=z[i];h=hv[i]
        r=[val(p,t)+t**(j+1)/((j+1)*h) for j,p in enumerate(Ms,1)]
        r[4]+=lam*v[i]/h
        sr=val(S,t)+nu*v[i]/h
        anc=(dot(hq,r)-sr)/val(hq,1)
        gp=[w-anc for w in r]
        g0=(val(R,t)-dot(hq[1:],gp))/hq[0]
        return [g0,*gp],anc
    res=[dot([w*c for w,c in zip(C,x)],qg)]
    for i in (3,4):
        m,_=moments(i)
        Q=hull(z[:i+1])
        for j in range(5-i):
            res.append(dot(Q,m[j:]))
    if not details:return res
    Q=add(add(T0,[w*gam for w in T1]),[w*qconst for w in L])
    return res, dict(a=a,z=z,x=x,hq=hq,hv=hv,g=g,alpha=alpha,gam=gam,
        q=Q, v=v,ps=ps,va=L, la=la, moments=moments, gpivot=dot(C,q1),lam=lam,nu=nu)
def vr_const(ctx,n,d=1):
    # The unit L(0)=1 keeps exact arithmetic generic.
    return ctx[2][0]*n/d


ctx=structure(AD,lambda t:AD(ib(t)))
square=[list(map(lambda a:AD(ib(a)),fromring(t))) for t in (A2,A1,q,p,r)]
def actual(y):
    # Variables (fourth, fifth and sixth normalized clocks; fourth h).
    a,t7,h5=AD(F(-1,50)),AD(F(-17,30)),AD(F(3,8))
    ys=[a,y[0],y[1],y[2],t7,y[3],h5]
    raw,data=model(ys,ctx,True)
    z=data['z'][3];k=1/data['hv'][3];e=data['lam']*data['v'][3]*k
    pow2,pow1,f0,f1,fe=[val(Q,z) for Q in square]
    return [raw[0], k+pow1/(2*pow2), e+(f0+f1*k)/fe, raw[-1]],data

mid=list(map(F,(
    "1.165890950619389637487747050793187206581951227161468219374789321",
    "1.291465379985199832763107247794702004173852992099338171369703756",
    "-0.173868868464357889198753108626782755167157653986965203509224025",
    "-1.031630084681812203505551705613022070199313549407424344305478341",
)))
rad=F(1,10**22)
C=[[F(z) for z in row.split()] for row in (
    "2.167880842806705 -0.046589757052141 -110.302879853543138 -3.396594277128553",
    "-17.099777849641565 0.016011817997905 -264.864719678573279 -8.232147361758327",
    "1115.196240440181373 0.035563466718253 -351.449565429321806 2.346620570697998",
    "-27.053996355397614 -0.482845319210894 1376.521094067203674 42.387684498023679",
)]
center,_=actual([AD(a) for a in mid])
box,data=actual([AD(I(a-rad,a+rad),[int(j==i) for j in range(4)])
                 for i,a in enumerate(mid)])
bound=lambda iv:max(abs(iv.lo),abs(iv.hi))
jac=[[z.ds[j] for j in range(4)] for z in box]
prejac=[[I(i==j)-sum(C[i][k]*jac[k][j] for k in range(4)) for j in range(4)]
        for i in range(4)]
assert max(sum(map(bound,r)) for r in prejac)<F(1,2)
assert max(bound(sum(C[i][j]*center[j].x for j in range(4))) for i in range(4))<rad/2
print("Strict exact four-dimensional interval contraction at radius 10^-22.")

assert data['alpha'].x.inside(F(340,100),F(341,100))
assert data['gam'].x.inside(F(131,100),F(132,100))
assert data['gpivot'].x.inside(F(-10,100),F(-9,100))
a=data['a'].x
z=[t.x for t in data['z']]
pc=[t.x for t in data['x']]
hh_exact=[t.x for t in data['hv']]
hg=[t.x for t in data['hq']]
release=[v.x for v in data['v']]
Q=list(map(lambda x:x.x,data['q']))
weightboxes=[
    (F(-246,10000),F(-245,10000)),(F(-201,10000),F(-199,10000)),
    (F(114,1000),F(116,1000)),(F(310,1000),F(312,1000)),
    (F(540,1000),F(543,1000)),(F(759,1000),F(762,1000)),
    (F(923,1000),F(926,1000)),
]
assert all(val(Q,I(lo)).sign()*val(Q,I(hi)).sign()==-1 for lo,hi in weightboxes)
assert all(hi<lo1 for (lo,hi),(lo1,hi1) in zip(weightboxes,weightboxes[1:]))
assert weightboxes[1][0]<a.lo<=a.hi<weightboxes[1][1]
assert val(Q,I(0)).sign() and val(Q,I(1)).sign()
all_nonw=[a*ib(dirty),*pc]
assert all((s-I(0)).sign() and (s-I(1)).sign() for s in all_nonw)
assert all((s-t).sign() for i,s in enumerate(all_nonw) for t in all_nonw[:i])
assert all(s.hi<lo or hi<s.lo for s in all_nonw for lo,hi in weightboxes)
assert all(t.sign() for t in hh_exact)
print("Seven live simple weighted roots, rational live anchor, all physical gaps and amplitudes.")

# Guard an explicitly usable non-anchor last proper g site.
w=I(*weightboxes[0])
Qp=[j*x for j,x in enumerate(Q)][1:]
for _ in range(45):
    u0=(w.lo+w.hi)/2
    s0=val(Q,I(u0)).sign()
    if not s0:break
    if s0==val(Q,I(w.lo)).sign():w=I(u0,w.hi)
    else:w=I(w.lo,u0)
vg=[x.x for x in data['g']]
pivot=-sum(g*c*val(Q,c)/((c-w)*w*val(Qp,w)) for g,c in zip(vg,pc))
assert pivot.sign() and (1-w).sign() and (w-a).sign()
print("Weighted reconstructed g pivot nonzero at the negative non-anchor proper root.")

# Recover the actual tilted prefix rows in normalized chronology. All
# rows are literal exact-by-formula at the boxed algebraic solution.
matrix=[[ib(h) for h in row] for row in A]
di,be=map(ib,(dirty,beta))
for i in range(3,7):
    moments,anchor=data['moments'](i)
    mh=[j.x for j in moments]
    nh=min(i+1,6)
    taps=imom(z[:nh],mh[:nh],start=0)+[I(0)]*(i+1-nh)
    row=[I(0),be*hh_exact[i]]+[hh_exact[i]*k for k in [*taps[:2],anchor.x,*taps[2:]]]
    row[0]=z[i]-sum(row)
    matrix.append(row)
assert [len(row) for row in matrix]==list(range(1,11))
chron=[I(0),di,*z[:2],I(1),*z[2:]]
Hphysical=[I(0),I(0),*hh_exact[:2],I(0),*hh_exact[2:]]
def near(a):
    assert a.lo<=0<=a.hi and a.inside(F(-1,10**9),F(1,10**9))
for i,row in enumerate(matrix):
    c0=chron[i]
    near(sum(row)-c0)
    near(dot(row,chron)-c0**2/2)
    if i!=1:near(dot(row,[t**2 for t in chron])-c0**3/3)
    if i>=6:
        j=i-3;h=hh_exact[j]
        near(row[1]-be*h)
        near(dot(row,Hphysical)/h-val([x.x for x in ctx[6]],c0))
        near(dot(row,[a*b for a,b in zip(Hphysical,chron)])/h-val([x.x for x in ctx[7]],c0)
             -data['nu'].x*release[j]/h)
        for k in (3,4,5):
            f=val([x.x for x in ctx[5][k-1]],c0)+be*di**k
            if k==5:f+=data['lam'].x*release[j]/h
            near((dot(row,[x**k for x in chron])-c0**(k+1)/(k+1))/h-f)
print("Independent enclosure replay of all ten causal rows and their tilted low primitives/actions.")
