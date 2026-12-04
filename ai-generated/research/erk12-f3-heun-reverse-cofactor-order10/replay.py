#!/usr/bin/env python3
"""Exact movable ERK10 construction and outward strict-order certificate."""
from pathlib import Path
import runpy, contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    setup=runpy.run_path(str(Path(__file__).with_name("reverse-cont5-native.py")))
globals().update({k:v for k,v in setup.items() if not k.startswith("__")})
from sympy.polys.agca.extensions import FiniteExtension
from math import prod
import mpmath as mp
mp.mp.dps=70
# Treat the monogenic irreducible quotient as a field for univariate exact division.
E.exquo=lambda u,v:u/v
E.quo=lambda u,v:u/v
Sx=S.symbols("Sx")
def pE(*cs):return S.Poly.from_dict({(i,):u for i,u in enumerate(cs)},Sx,domain=E)
Xp=pE(e0,e1)
Ip=pE(e1)
Hp= 66*Xp**4-132*Xp**3+84*Xp*Xp-18*Xp+Ip
GJ=((2*Xp-Ip)*Hp).mul_ground(e1/132)
QJ=(27720*Xp**6-83160*Xp**5+93030*Xp**4-47460*Xp**3+10689*Xp*Xp-819*Xp+Ip*5).mul_ground(e1/27720)
Rfix=Xp-pE(Re)
Cshape=(Xp-Ip)*Rfix
L0,U0p,W0,V0=[inj(af.convert(F(j,14)))for j in [9,10,11,12]]
HF=pE(e1)
for u in T5[1:5]+[L0,U0p,W0,V0]:HF*=Xp-pE(u)
assert HF.degree()==8
assert HF.gcd(GJ).degree()==0
def ev(p,v):
    a=e0
    for w in p.rep.to_list():a=a*v+w
    return a
AA=(QJ*HF).rem(GJ)
AR=AA.invert(GJ)
a0=T5[0]
rho={e0:e0}
rho[V0]=V0**2/(2*a0)
rho[W0]=W0**2*(3*V0-2*W0)/(2*a0*V0)
Dv=Xp*Rfix # pinned at origin and numerator's unshared root
Ds0p=[-t*ev(GJ,t)/(rho[t]*ev(Dv,t))for t in (W0,V0)]
Dline=pE(Ds0p[0])+(Xp-pE(W0)).mul_ground((Ds0p[1]-Ds0p[0])/(V0-W0))
Dquad=(Xp-pE(W0))*(Xp-pE(V0))
def affd(dd):
    return Dv*(Dline+Dquad.mul_ground(dd))
Rem=lambda Dp:(AR*Cshape*Dp).rem(GJ)
RP0=Rem(affd(e0))
RP1=Rem(affd(e1))-RP0
alpha0=-ev(GJ,Q)
# Isolate the last literal fifth root more tightly than the other roots.
yi=ff.intervals(eps=F(1,10**85))[0][0]
def Gsign(v):return sgn(out_at(G5,(v,v)))
rl,rh=root_bracks[2]
sl=Gsign(rl)
for _ in range(180):
    m=(rl+rh)/2
    sm=Gsign(m)
    if sm==0:break
    if sm==sl:rl=m
    else:rh=m
vb=(rl,rh)
Ym=mp.mpf(str(S.N((yi[0]+yi[1])/2,67)))
Vm=mp.mpf(str(S.N((vb[0]+vb[1])/2,67)))
def mpq(c):return mp.mpf(int(c.numerator))/mp.mpf(int(c.denominator))
def maf(c):return mp.polyval(list(map(mpq,c.to_list())),Ym)
def me(c):return mp.polyval(list(map(maf,c.rep.to_list())),Vm)
print('Selected y and fifth T',mp.nstr(Ym,28),mp.nstr(Vm,28),flush=True)
print('R0 and rough/other early T',*[mp.nstr(me(t),15)for t in [Re]+T5],flush=True)
def outE(c):
    out=(F(0),F(0))
    for t in c.rep.to_list():out=intadd(intmul(out,vb),outa(t))
    return out
def outP(p,z):
    out=(F(0),F(0))
    for c in p.rep.to_list():out=intadd(intmul(out,(z,z)),outE(c))
    return out

# Selected real branches, with rational sign brackets (no numerical search).
dd=inj(af.one)
dE=affd(dd)
rp=RP0+RP1
amp=alpha0/ev(rp,Q)
pMid=GJ+rp.mul_ground(amp)
assert amp!=e0 and ev(pMid,Q)==e0
co=(None,[(F(833925663,10000000000),F(27310177,312500000)),
          (F(529279493,2000000000),F(1343198733,5000000000)),
          (F(198515511,400000000),F(156340243,312500000)),
          (F(9123555881,10000000000),F(4581777941,5000000000)),
          (F(9663028137,10000000000),F(4851514069,5000000000))])
assert all(0<L<R<1 and sgn(outP(pMid,L))*sgn(outP(pMid,R))==-1 for L,R in co[1])
assert all(co[1][i][1]<co[1][i+1][0] for i in range(4))
def outInt(p,u):
    a=(F(0),F(0))
    for c in p.rep.to_list():a=intadd(intmul(a,u),outE(c))
    return a
def real_nonzeroD_to_guard(u):
    L,R=u
    for i in range(64):
        if sgn(outInt(dE,(L,R))):return True
        mid=(L+R)/2
        si=sgn(outP(pMid,mid))
        if not si:return False
        if sgn(outP(pMid,L))*si==-1:R=mid
        else:L=mid
    return False
fixed=T5[:-1]+[Re,L0,U0p,W0,V0,e0,e1]
assert all(all(hi<L or lo>R for lo,hi in [outE(v)] for L,R in co[1])for v in fixed)
assert all(real_nonzeroD_to_guard(u)for u in co[1])
print("Certified independent five real middle brackets and d/C guards:",co[1],flush=True)

# The actual late columns and five-receiver guard lie in the sextic field.
u0,w0,v0,l0=map(F,["5/7","11/14","6/7","9/14"])
af1,af0=af.one,af.zero
r6=R0
a6=af.convert(F(19,35))
T6={c:af.convert(c)for c in (F(0),u0,w0,v0,l0)}
def gJ(t):return (2*t-af1)*(66*t**4-132*t**3+84*t*t-18*t+af1)/132
wv,vv=T6[w0],T6[v0]
rhov=vv*vv/(2*a6);rhow=wv*wv*(3*vv-2*wv)/(2*a6*vv)
def dd6(t):return t*(t-r6)
ww=-wv*gJ(wv)/(rhow*dd6(wv)); vv0=-vv*gJ(vv)/(rhov*dd6(vv))
def d6(t):return dd6(t)*(ww+(t-wv)*(vv0-ww)/(vv-wv)+(t-wv)*(t-vv))
d0p=lambda *cs:S.Poly.from_dict({(i,):j for i,j in enumerate(cs)},Sx,domain=af)
x6=d0p(af0,af1)
one6=d0p(af1)
def d6eval(p,t):
    rr=af0
    for c in p.rep.to_list():rr=rr*t+c
    return rr
d6p=(x6*(x6-d0p(r6)))*(d0p(ww)+(x6-d0p(wv)).mul_ground((vv0-ww)/(vv-wv))+(x6-d0p(wv))*(x6-d0p(vv)))
J6p=((2*x6-one6)*(66*x6**4-132*x6**3+84*x6*x6-18*x6+one6)).mul_ground(af1/132)
assert d6p.gcd(J6p).degree()==0 and d6p.degree()==4
assert all(gJ(t)!=af0 and d6(t)!=af0 and t!=r6 for t in [af.convert(F(1,5)),af.convert(F(15,43)),Y,Z]+list(T6.values())[1:])
rh6={k:(af0 if not k else -t*gJ(t)/d6(t))for k,t in T6.items()}
assert rh6[w0]==rhow and rh6[v0]==rhov
Mtail={}
r0t=[-af1,-a6,-2*a6*vv/3]
s0vals={}
n0vals={}
def lag6(ts,fs,y):
    return sum((v*prod((y-u)/(t-u)for u in ts if u!=t)for t,v in zip(ts,fs)),af0)
for site,ls in [(v0,[F(0)]),(w0,[v0,F(0)]),(u0,[w0,v0,F(0)]),(l0,[u0,w0,v0,F(0)])]:
    t=T6[site]
    ns=[T6[j]for j in ls]
    rhs=[t**(n+1)/(n+1)+f*rh6[site]for n,f in enumerate(r0t)]
    if len(ls)==4:
        nts=list(s0vals)
        rhs.append(t**4/4+lag6([T6[u]for u in nts],[s0vals[u]for u in nts],t)*rh6[site])
    A=DomainMatrix([[u**i for u in ns]for i in range(len(ls))],(len(ls),len(ls)),af)
    sol=[x[0]for x in A.inv().matmul(DomainMatrix([[d]for d in rhs[:len(ls)]],(len(ls),1),af)).to_list()]
    assert all(sum((h*u**k for h,u in zip(sol,ns)),af0)==v for k,v in enumerate(rhs))
    n0vals[site]=sum((h*rh6[j]for h,j in zip(sol,ls)),af0)/rh6[site]
    s0vals[site]=(sum((h*u**3 for h,u in zip(sol,ns)),af0)-t**4/4)/rh6[site]
    Mtail[site]=(ls,sol)
def interpol6(dic):
    result=d0p(af0)
    for site,z in dic.items():
        t=T6[site]
        result+=(prod((x6-d0p(T6[u])).mul_ground(af1/(t-T6[u])) for u in dic if u!=site)).mul_ground(z)
    return result
S3=interpol6({i:z for i,z in s0vals.items()if i!=l0})
N3=interpol6(n0vals)
assert S3.degree()==2 and N3.degree()==3
assert d6eval(S3,T6[l0])==s0vals[l0]
dtail=[l0,u0,w0,v0,F(0)]
delta=sum((rh6[i]/af.convert(prod(i-j for j in dtail if i!=j))for i in dtail),af0)
assert delta!=af0
print("Exact cubic N, quadratic D3, and nonzero late-five divided difference; all four literal late columns.",flush=True)

# Outward interval certificate for a literal grade-eleven failure of the full exact construction.
mp.iv.dps=95
I=mp.iv
def ic(v):
    q=F(v)
    return I.mpf(int(q.p))/int(q.q)
def irange(a,b):
    return I.mpf([ic(a).a,ic(b).b])
Iy=irange(*yi); Iv=irange(*vb)
def ih(cs,x):
    val=I.mpf(0)
    for q in cs:val=val*x+q
    return val
def iva(x):return ih([ic(c)for c in x.to_list()],Iy)
def ive(x):return ih([iva(c)for c in x.rep.to_list()],Iv)
def ivsum(xs):return sum(xs,I.mpf(0))
def idot(a,b):return ivsum(x*y for x,y in zip(a,b))
def ilag(v,ns,ys):
    return ivsum(w*prod((v-u)/(t-u)for j,u in enumerate(ns)if i!=j)for i,(t,w)in enumerate(zip(ns,ys)))
def refine(lo,hi):
    slo=sgn(outP(pMid,lo))
    assert slo and slo==-sgn(outP(pMid,hi))
    for _ in range(142):
        m=(lo+hi)/2
        s=sgn(outP(pMid,m))
        if not s:break
        if s==slo:lo=m
        else:hi=m
    return (lo,hi)
other=[bx for bx in co[1]if not (bx[0]<vb[0]<vb[1]<bx[1])]
assert len(other)==4
newT=[ive(v)for v in T5[:-1]]+[Iv]+[irange(*refine(*bx))for bx in other]+[ic(v)for v in [l0,u0,w0,v0,0]]
assert len(newT)==15
pdc=[ive(e)for e in dE.rep.to_list()]
rrr=ive(Re);amp1=ive(amp)
J5i=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
wsc=lambda t:J5i(t)/(t-rrr)
def uv(t):
    if t==0:return I.mpf(0)
    return wsc(t)*ilag(t,newT[1:3],[iva(Uvec[j].rep.nth(0))/wsc(newT[j])for j in (1,2)])
def zv(t,z):
    if t==0:return I.mpf(0)
    return wsc(t)*ilag(t,newT[1:4],[iva(w.rep.nth(0))for w in Zco[z]])
def drf(v):
    return ih(pdc,v)
def hder(i):
    q=I.mpf(1)
    for j in range(1,14):
        if i!=j:q*=newT[i]-newT[j]
    return q
la=[I.mpf(0)]+[-amp1*(t-rrr)*drf(t)/(t*J5i(t)*hder(i))for i,t in enumerate(newT[1:14],1)]+[I.mpf(1)/42]
rho=[I.mpf(0)]+[-t*J5i(t)/drf(t)for t in newT[1:-1]]+[I.mpf(0)]
def solve_iv(matrix,b):
    m=len(matrix)
    ar=[list(x)+[y]for x,y in zip(matrix,b)]
    for j in range(m):
        i=max(range(j,m),key=lambda k:abs(float(ar[k][j].mid)))
        ar[i],ar[j]=ar[j],ar[i]
        jj=ar[j][j]
        assert 0 not in jj
        for k in range(j,m+1):ar[j][k]/=jj
        for i in range(j+1,m):
            uv=ar[i][j]
            for k in range(j+1,m+1):ar[i][k]-=uv*ar[j][k]
            ar[i][j]=I.mpf(0)
    out=[I.mpf(0)]*m
    for j in range(m-1,-1,-1):
        out[j]=ar[j][-1]-idot(ar[j][j+1:m],out[j+1:])
    return out
Ti0=I.mpf(0)
BI=[[Ti0]*15 for _ in newT]
for i in range(5):
    for j in range(i):BI[i][j]=iva(B8[i][j].rep.nth(0))
for j,(v,v1) in enumerate(V5free):BI[5][j]=ive(v)
Nj=lambda x:ih([iva(q)for q in N3.rep.to_list()],x)
Ds=lambda x:ih([iva(q)for q in S3.rep.to_list()],x)
rec=[10,11,12,13,14]
Va=[[newT[j]**k for j in rec]for k in range(4)]+[[rho[j]for j in rec]]
a=newT[0]
cAj=[-1,-a,-2*a*newT[13]/3]
for k in range(6,10):
    t=newT[k]
    rhs=[t**(i+1)/(i+1)+z*rho[k]for i,z in enumerate(cAj)]+[t**4/4+Ds(t)*rho[k],Nj(t)*rho[k]]
    vv=solve_iv(Va,rhs)
    for j,w in zip(rec,vv):BI[j][k]=la[k]*w/la[j]
for k,clock in enumerate([l0,u0,w0,v0],10):
    ts,ws=Mtail[clock]
    for t,w in zip(ts,ws):
        j=14 if not t else [l0,u0,w0,v0].index(t)+10
        BI[j][k]=la[k]*iva(w)/la[j]
fJ=lambda t:-(1-t)**2*(2*t+1)/6
fJt=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
fJJ=lambda t:-(1-t)**3*(1+t)/12
def imd(t):
    x=1-t
    return [1-x,3*x*(1-x),3*x*x-2*x]
def imi(t):
    x=1-t
    return [x-x*x/2,3*x*x/2-x**3,x**3-x*x]
def oldP(t):
    return [ive(z)for z in fprof(t)[:3]]
tlist=list(trees(5))
req=[tlist[j]for j in (0,2,7)]
def basis(t,i):
    x=1-t
    o=[t*(t-1),t*t*(t-1),fJ(t) if i else Ti0]
    for b in req:
        if i==0:act=ive(fprof(b)[3])
        else:
            act=x**4
            if len(b)==1 and n(b[0])==4:act+=-24*(1-oldP(b[0])[2])*uv(t)
        o.append(act-idot(imd(t),oldP(b)))
    return o
def itarget(t):
    return [fJ(t),fJt(t),fJJ(t)+uv(t)]+[(1-t)**5/5+zv(t,w)-idot(imi(t),oldP(w))for w in req]
Bval=[basis(t,i)for i,t in enumerate(newT)]
for i in range(6,15):
    h=itarget(newT[i])
    rhs=[h[k]-ivsum(BI[i][j]*Bval[j][k]for j in range(6,i))for k in range(6)]
    BI[i][:6]=solve_iv(list(zip(*Bval[:6])),rhs)
Xc=[1-t for t in newT]
S6pure=[x**5-x for x in Xc]
error6=[x*x/2-x**6/6+idot(row,S6pure)for x,row in zip(Xc,BI)]
fall=6*ivsum(w*x**4*r for w,x,r in zip(la,Xc,error6))
assert ic(F("-0.0015520"))<fall<ic(F("-0.0015519"))
print("Certified original order-eleven failing residual (four leaves plus size-six bush): -0.0015520 < residual < -0.0015519.",flush=True)

