#!/usr/bin/env python3
"""Certify eight real equations and replay the original rooted conditions."""
from pathlib import Path
from functools import lru_cache
from math import prod
import runpy, contextlib, io, mpmath as mp, sys
from hashlib import sha256
base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "erk12-f3-heun-reverse-cofactor-order10"
for name, pin in [
    ("reverse-xsing.py","4c33f981842f6c324ecd3b9e39b66947d15a8d03f0af286f78a3b3f14431e6bf"),
    ("reverse-cont5-native.py","c5284cde781a2fcbfea3532d165c0a72032027261b7c8c661f7ed3c2ef601616"),
]:
    assert sha256((base / name).read_bytes()).hexdigest() == pin, name
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path(str(base / "reverse-cont5-native.py"))
    ys=d["ff"].intervals(eps=d["F"](1,10**85))[0][0]
    d["out_at"].__globals__["yi"]=ys
    vbl,vbr=d["root_bracks"][2]
    vsg=d["sgn"](d["out_at"](d["G5"],(vbl,vbl)))
    for _ in range(228):
        y=(vbl+vbr)/2
        ys0=d["sgn"](d["out_at"](d["G5"],(y,y)))
        if not ys0:break
        if ys0==vsg:vbl=y
        else:vbr=y
F=d["F"]
assert d["sgn"](d["out_at"](d["G5"],(vbl,vbl)))*d["sgn"](d["out_at"](d["G5"],(vbr,vbr)))==-1
assert vbr-vbl < F(1,10**71)
vbs=vbl,vbr
n,trees=d["n"],d["trees"]
B8=d["B8"]; V5=d["V5free"]
namb=8
mp.mp.dps=90
mp.iv.dps=98

class AD:
    def __init__(self,v,g=None):
        self.v=mp.iv.mpf(v)
        self.g=[mp.iv.mpf(0)]*namb if g is None else g
    @classmethod
    def wrap(cls,x):return x if isinstance(x,cls) else cls(x)
    def __add__(u,x):
        w=u.wrap(x);return AD(u.v+w.v,[x+y for x,y in zip(u.g,w.g)])
    __radd__=__add__
    def __neg__(u):return AD(-u.v,[-x for x in u.g])
    def __sub__(u,x):return u+-u.wrap(x)
    def __rsub__(u,x):return u.wrap(x)+-u
    def __mul__(u,x):
        w=u.wrap(x);return AD(u.v*w.v,[x*w.v+u.v*y for x,y in zip(u.g,w.g)])
    __rmul__=__mul__
    def __truediv__(u,x):
        w=u.wrap(x);assert 0 not in w.v
        h=u.v/w.v
        return AD(h,[(x-h*y)/w.v for x,y in zip(u.g,w.g)])
    def __rtruediv__(u,x):return u.wrap(x)/u
    def __pow__(u,p):
        assert isinstance(p,int) and p>=0
        if p==0:return AD(1)
        h=p*u.v**(p-1)
        return AD(u.v**p,[h*x for x in u.g])
    def __repr__(u):return str(u.v)
def ci(t):
    if hasattr(t,'numerator'):
        return mp.iv.mpf(int(t.numerator))/int(t.denominator)
    return mp.iv.mpf(t)
def rg(lo,hi):return mp.iv.mpf([ci(lo).a,ci(hi).b])
def mid(q):
    v=(q.v if isinstance(q,AD)else q)
    return mp.mpf(v.mid) if hasattr(v,'mid')else mp.mpf(v)
def sc(c,iv=False):
    if not iv:
        if hasattr(c,'numerator'):return mp.mpf(int(c.numerator))/int(c.denominator)
        return mp.mpf(c)
    v=ci(c)
    return AD(v)
def const(iv):
    Y=AD(rg(*ys))if iv else sc((ys[0]+ys[1])/2)
    V=AD(rg(*vbs))if iv else sc((vbs[0]+vbs[1])/2)
    def hh(cs,t):
        out=sc(0,iv)
        for x in cs:out=out*t+x
        return out
    f=lambda a:hh([sc(v,iv)for v in a.to_list()],Y)
    e=lambda a:hh([f(v)for v in a.rep.to_list()],V)
    Z=d["Zco"];T0=[e(t)for t in d["T5"]]
    U=[f(d["Uvec"][j].rep.nth(0))for j in (1,2)]
    Zc=[[f(z.rep.nth(0))for z in Z[t]]for t in trees(5)]
    bp=[[sc(0,iv)]*15 for _ in T0]
    for i in range(5):
        for j in range(i):bp[i][j]=f(B8[i][j].rep.nth(0))
    for j,(q,_) in enumerate(V5):bp[5][j]=e(q)
    fmt=lambda t:[e(q)for q in d["fprof"](t)[:4]]
    tr5=list(trees(5));tr6=list(trees(6))
    p5=[fmt(t)for t in tr5];p6=[fmt(t)for t in tr6]
    fcu=lambda t:-24*(1-fmt(t)[2])
    c5=[fcu(t[0])if len(t)==1 and n(t[0])==4 else sc(0,iv)for t in tr5]
    c6=[next((fcu(c)for c in t if n(c)==4),sc(0,iv))for t in tr6]
    zi=[tr5.index(t[0])if len(t)==1 and n(t[0])==5 else -1 for t in tr6]
    J=[]
    ctx=mp.iv if iv else mp
    for eps in [-1,1]:
        u=(9+eps*ctx.sqrt(15))/66
        for sg in [-1,1]:
            val=(1+sg*ctx.sqrt(1-4*u))/2
            J.append(AD(val) if iv else val)
    J.append(sc("0.5",iv))
    return T0,e(d["Re"]),U,Zc,bp,p5,p6,c5,c6,zi,J,sc(0,iv),sc(1,iv)
CM=const(False)
def dot(a,b):return sum((u*v for u,v in zip(a,b)),0)
def lag(t,x,y):
    return sum((v*prod((t-s)/(q-s)for k,s in enumerate(x)if j!=k)for j,(q,v) in enumerate(zip(x,y))),0)
def solve(A,b):
    k=len(A)
    g=[list(r)+[x]for r,x in zip(A,b)]
    for j in range(k):
        i=max(range(j,k),key=lambda i:abs(mid(g[i][j])))
        g[j],g[i]=g[i],g[j]
        p=g[j][j]
        for i in range(j+1,k):
            w=g[i][j]/p
            for h in range(j+1,k+1):g[i][h]-=w*g[j][h]
    q=[0]*k
    for j in reversed(range(k)):
        q[j]=(g[j][k]-dot(g[j][j+1:k],q[j+1:]))/g[j][j]
    return q
def poly(T):return (2*T-1)*(66*T**4-132*T**3+84*T**2-18*T+1)/132
def companion(T):return (27720*T**6-83160*T**5+93030*T**4-47460*T**3+10689*T**2-819*T+5)/27720
def fit(T,pars,CM=CM,details=False,pivs=(19,14,18),chron=(1,0,2,3)):
    T0,r,Uc,Zc,BP,p5,p6,c5,c6,zi,J,zr,one=CM
    a,b,x,y,z,vf=T0
    l,u,w,v,di=pars
    qscale=[v,w,u,l]
    XA=[a,b,x,y,z,vf]+list(T)+[l,u,w,v,zr]
    r0=(-one,-a,-2*a*v/3)
    rv=v*v/(2*a);rw=w*w*(3*v-2*w)/(2*a*v)
    vv=-poly(v)/((v-r)*rv);ww=-poly(w)/((w-r)*rw)
    q2=lambda t:lag(t,[w,v],[ww,vv])+di*(t-w)*(t-v)
    dg=lambda t:t*(t-r)*q2(t)
    rho=lambda t:-poly(t)/((t-r)*q2(t))
    F1=lambda t:lag(t,[b,x],[Uc[0]*(b-r)/poly(b),Uc[1]*(x-r)/poly(x)])
    p=lambda t:q2(t)*F1(t)
    def place(t,nodes,high=None):
        rt=rho(t)
        m=len(nodes)
        y=[t**(j+1)/(j+1)+r0[j]*rt for j in range(min(3,m))]
        if m==4:y.append(t**4/4+high*rt)
        return solve([[s**j for s in nodes]for j in range(m)],y)
    knots=[v,w,u]
    tails=[[],[],[],[]]; nval=[];sval=[]
    rknown={0:zr,13:rv,12:rw,11:rho(u),10:rho(l),14:zr}
    for k,t in enumerate(knots):
        rows=([14],[13,14],[12,13,14])[k]
        n0=place(t,[XA[j]for j in rows])
        tails[3-k]=(rows,n0)
        nval.append(dot(n0,[rknown[j]for j in rows])/rho(t))
        sval.append((dot(n0,[XA[j]**3 for j in rows])-t**4/4)/rho(t))
    def coeff(vals):
        return solve([[one,t,p(t)]for t in knots],vals)
    nc,sc0=coeff(nval),coeff(sval)
    cr=lambda c,t:dot(c,[one,t,p(t)])
    lr=[11,12,13,14]
    taps=place(l,[XA[j]for j in lr],cr(sc0,l))
    tails[0]=(lr,taps)
    late=dot(taps,[rknown[j]for j in lr])-cr(nc,l)*rho(l)
    Hf=[b,x,y,z,l,u,w,v]
    vJ=[(t-1)*(t-r)*dg(t)/(companion(t)*prod(t-y for y in Hf))for t in J]
    amp=-poly(vf)/lag(vf,J,vJ)
    midf=lambda t:poly(t)+amp*lag(t,J,vJ)
    Mvals=[midf(t)for t in T]
    hd=lambda i:prod(XA[i]-XA[j]for j in range(1,14)if i!=j)
    lam=[zr]+[-amp*(XA[i]-r)*dg(XA[i])/(XA[i]*poly(XA[i])*hd(i))for i in range(1,14)]+[one/42]
    nu=[zr]+[amp*(XA[i]-r)/hd(i)for i in range(1,14)]+[zr]
    rt=[zr]+[rho(t)for t in XA[1:14]]+[zr]
    H=[[la*t**4 for t,la in zip(XA,lam)],[t*z for t,z in zip(XA,nu)],[p(t)*z for t,z in zip(XA,nu)]]
    rec=list(range(10,15))
    va=[[XA[i]**k for i in rec]for k in range(4)]+[[rt[i]for i in rec]]
    B=[q[:]for q in BP]+[[zr]*15 for _ in range(9)]
    for j in range(6,10):
        t=XA[j]
        rhs=[t**(k+1)/(k+1)+r0[k]*rt[j]for k in range(3)]+[t**4/4+cr(sc0,t)*rt[j],cr(nc,t)*rt[j]]
        vj=solve(va,rhs)
        for i,h in zip(rec,vj):B[i][j]=h*lam[j]/lam[i]
    for j,(rows,vj) in enumerate(tails,10):
        for i,h in zip(rows,vj):B[i][j]=h*lam[j]/lam[i]
    def DD(t):
        x=1-t
        return [t,3*x*t,3*x*x-2*x]
    def ID(t):
        x=1-t
        return [x-x*x/2,3*x*x/2-x**3,x**3-x*x]
    Hk=lambda t:-(1-t)**2*(2*t+1)/6
    Hkt=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
    HHk=lambda t:-(1-t)**3*(1+t)/12
    W=[zr]+[poly(t)/(t-r)for t in XA[1:14]]+[zr]
    U=[w*F1(t)for w,t in zip(W,XA)]
    Z=[[w*lag(t,[b,x,y],q)for t,w in zip(XA,W)]for q in Zc]
    ss5=[0,2,7]
    M=[];Y=[]
    for i,t in enumerate(XA):
        X=1-t
        Yi=[Hk(t),Hkt(t),HHk(t)+U[i]]
        Mi=[t*(t-1),t*t*(t-1),Hk(t) if i else zr]
        for j in ss5:
            p5t=X**4+c5[j]*U[i]if i else p5[j][3]
            Mi.append(p5t-dot(p5[j][:3],DD(t)))
            Yi.append(X**5/5+Z[j][i]-dot(p5[j][:3],ID(t)))
        M.append(Mi);Y.append(Yi)
    M6=[tuple(s)for s in zip(*M[:6])]
    for i in range(6,15):
        rhs=[yi-dot([row[j]for row in M[6:i]],B[i][6:i])for j,yi in enumerate(Y[i])]
        B[i][:6]=solve(M6,rhs)
    L=[];C=[];sense=[]
    for j in range(6,10):
        tj=XA[j]
        cnt=solve(va,[-tj**k for k in range(4)]+[-rt[j]])
        aa=[zr]*15;aa[j]=one
        for i,vj in zip(rec,cnt):aa[i]=vj*lam[j]/lam[i]
        L.append([dot(h,aa)for h in H]);sense.append(aa)
        ac=solve(M6,[-w for w in M[j]])
        cc=ac+[zr]*9;cc[j]=one;C.append(cc)
    Lm=[list(r)for r in zip(*(L[j]for j in chron[1:]))]
    sus=[];err=[];Rt=[]
    for j in (range(20)if details else pivs):
        sj=[((1-t)**5+c6[j]*(1-t)*U[i]+(5*Z[zi[j]][i] if zi[j]>=0 else zr)if i else p6[j][3])-dot(p6[j][:3],DD(t))for i,t in enumerate(XA)]
        ej=[dot(B[i],sj)+dot(p6[j][:3],ID(t))-(1-t)**6/6 for i,t in enumerate(XA)]
        sus.append(sj);err.append(ej)
        Rt.append([dot(C[k],sj)for k in chron[:3]])
    ff=[[-dot(h,err[j])for h in H]for j in pivs]if details else [[-dot(h,e)for h in H]for e in err]
    rr=[Rt[j]for j in pivs]if details else Rt
    rhs=[list(s)for s in zip(*(solve(Lm,b)for b in ff))]
    X=[solve(rr,u)for u in rhs]
    clear=[late]+Mvals+[X[0][1],X[0][2],X[1][2]]
    if details:return clear,(XA,lam,nu,B,C,sense,chron,X,M,H,p5,p6,sus,err,Lm,rr,nc,sc0,amp,rt,DD,ID)
    return clear
# Last v fixed to a *rational* decimal, not a movable high precision variable.
vfix="0.73163536"
def mapfit(ys,CM=CM,details=False):
    s=list(ys)
    return fit(s[4:],s[:3]+[sc(vfix,isinstance(s[0],AD)),s[3]],CM,details)
def cast_A(data):
    XA,lam,nu,B,C,sense,o,X,*rest=data
    dd,idf=rest[-2:]
    for i in range(3):
        for j in range(i+1):
            for k in range(15):
                for h in range(15):
                    B[k][h]+=X[i][j]*sense[o[i+1]][k]*C[o[j]][h]
    perm=list(range(6))+[6+j for j in o]+list(range(10,15))
    B=[[B[i][j]for j in perm]for i in perm]
    T=[XA[i]for i in perm];lam=[lam[i]for i in perm];nu=[nu[i]for i in perm]
    ze=T[14];one=1+ze
    A=[[ze]*19 for _ in range(19)]
    A[1][0]=one;A[2][:2]=[one/2,one/2]
    ix=list(range(3,17))+[18];a=T[0]
    D=[dd(t)for t in T];ID=[idf(t)for t in T]
    for i,j in enumerate(ix):
        A[j][:3]=[ID[i][k]-dot(B[i],[r[k]for r in D])for k in range(3)]
        for k,h in enumerate(ix):A[j][h]=B[i][k]
    A[17][:3]=[ID[0][k]+dot(nu,[r[k]for r in D])for k in range(3)]
    for k,j in enumerate(ix):A[17][j]=-nu[k]
    A[18][17]=-a/lam[-1]; A[18][3]-=A[18][17]
    b=[one/42,ze,ze,one]+lam[1:-1]+[-one,lam[-1]]
    return A,b,T
def rigproof(center):
    rad=F(1,10**42)
    CI=const(True)
    v0=[AD(ci(t))for t in center]
    X=[]
    for i,t in enumerate(center):
        e=[mp.iv.mpf(int(i==j))for j in range(8)]
        X.append(AD(rg(t-rad,t+rad),e))
    J=mapfit(X,CI)
    F0=mapfit(v0,CI)
    P=mp.inverse(mp.matrix([[mid(x)for x in t.g]for t in J]))
    R=[[ci(F(mp.nstr(P[i,j],75)))for j in range(8)]for i in range(8)]
    nm=lambda a:mp.iv.fabs(a).b
    zerr=max(nm(sum(R[i][j]*F0[j].v for j in range(8)))for i in range(8))
    jerr=max(sum(nm(int(i==k)-sum(R[i][j]*J[j].g[k]for j in range(8)))for k in range(8)).b for i in range(8))
    assert jerr < ci(F(1,2)) and zerr<ci(rad/2)
    print('Certified contraction: radius 10^-42, residual <',mp.nstr(mid(zerr),6),'Jacobian error <',mp.nstr(mid(jerr),6),flush=True)
    _,data=mapfit(X,CI,details=True)
    T,lam,nu,B,C,sense,o,Q,Lo,Hi,p5,p6,Sj,Ej,Lm,Rm,nc,sc0,amp,rt,DD,ID=data
    nz=lambda v:0 not in v.v
    sep=min(mp.iv.fabs((t-s).v).a for i,t in enumerate(T+[AD(1), CI[1]])for s in (T+[AD(1),CI[1]])[i+1:])
    assert sep>ci(F(1,1000))
    sm=min(mp.iv.fabs(t.v).a for t in lam[1:])
    assert sm>ci(F(1,10**8))
    assert nz(amp) and nz(nc[2]) and nz(sc0[2]) and nz(X[3])
    uu=CI[2]
    r=CI[1]
    he,se=T[1:3]
    assert nz((uu[1]*(se-r)/poly(se)-uu[0]*(he-r)/poly(he))/(se-he))
    r=CI[1]
    t=T[13]
    a=T[0]
    assert nz(a*a-2*a*t/3)
    c2=[t for t in T[1:14]]
    # Rows at the thirteen honest roots avoid the five exact Jacobi labels.
    assert all(nz(poly(t))for t in c2)
    print('Certified noncollision gap >',mp.nstr(mid(sep),8),'and min nonzero score >',mp.nstr(mid(sm),8),flush=True)
    assert all(nz(poly(t))for t in [r])
    A,b,T=cast_A(data)
    Ai=[[a.v if isinstance(a,AD)else mp.iv.mpf(a)for a in row]for row in A]
    bi=[q.v if isinstance(q,AD)else mp.iv.mpf(q)for q in b]
    @lru_cache(None)
    def p(t):
        v=[mp.iv.mpf(1)]*len(b)
        for c in t:v=[n(c)*x*dot(row[:i],p(c)[:i])for i,(row,x)in enumerate(zip(Ai,v))]
        return tuple(v)
    t=((),(),(),(),(),((),(),(),(),()))
    err=dot(bi,p(t))-mp.iv.mpf(1)/12
    assert n(t)==12 and ci(F("-0.0000506589300"))<err<ci(F("-0.0000506589298"))
    print('Certified strict order 11: original order-12 residual in (-0.0000506589300, -0.0000506589298)',flush=True)
    assert all(Ai[i][j] == 0 for i in range(19)for j in range(i,19))
    @lru_cache(None)
    def gam(t):return n(t)*prod(gam(c)for c in t)
    @lru_cache(None)
    def phi(t):
        if not t:return tuple(mp.iv.mpf(1)for _ in bi)
        children=[phi(c)for c in t]
        return tuple(prod(dot(row[:i],u[:i])for u in children)for i,row in enumerate(Ai))

    total=0;errub=mp.iv.mpf(0)
    for k in range(1,12):
        for t in trees(k):
            e=dot(bi,p(t))-mp.iv.mpf(1)/k
            assert 0 in e,(k,t,str(e))
            lit=dot(bi,phi(t))-mp.iv.mpf(1)/gam(t)
            assert 0 in lit,(k,t,str(lit))
            ee=max(nm(e),nm(lit))
            if ee>errub:errub=ee
            total+=1
    assert total==3047
    assert errub<ci(F("1.384e-18"))
    print('Two original recursions each cover all 3047 trees through 11; every enclosure contains zero, with norm < 1.384e-18',flush=True)
if __name__=="__main__":
    center=[F(t)for t in Path(__file__).with_name('center.txt').read_text().split()]
    assert len(center)==8
    rigproof(center)
