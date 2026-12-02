#!/usr/bin/env python3
"""Guarded later-repeat 21-stage DIRK14 scalar attachment and literal assembly."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from math import prod
from pathlib import Path
import sys
from flint import arb_poly as Apoly
from sympy import Rational as Q

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
LATE=BASE/"dirk14-later-repeat-reverse-eleven"
OLD=BASE/"dirk13-two-free-copy-eight-bank"
def pin(leaf,digest):
    path=leaf/"SHA256SUMS"
    blob=path.read_bytes()
    assert sha256(blob).hexdigest()==digest
    for line in blob.decode().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((leaf/f).read_bytes()).hexdigest()==h

for name,h in (
    ("dirk14-later-repeat-reverse-eleven","08096ad1e9291161a8af714e57875ca33de676ab3b64a95c82e81d6b5c14f72e"),
    ("dirk14-twenty-polar-root-diagnostic","9a8d66ab32221a602329a3ea89b0043aa042e38934a3f2ab59595473691d8789"),
    ("dirk14-moving-high-two-gates","0a5da541fa1effaf0879953ca0657078d9f801d507d363d1e5a1c94bae2dd008"),
    ("dirk14-twenty-one-restored","fcf11251870ceb8a671b4a538d0bf7669fc9ab550ba604cb55870913fb081ccf"),
    ("dirk14-twenty-repeated-pair-gates","1b52f552f665c7539f1195965162328b741befcf061e931f27ada36a7fc8d1b1"),
    ("dirk13-two-free-copy-eight-bank","c1af631fc070c8e10242c6934f521d24bc098f97835e4e963e856ff2746069fb"),
):
    pin(BASE/name,h)

sys.path.insert(0,str(LATE))
from later import ingress
from chart import B,D,Mx,ctx,dp,fit,guard,hull,jac,norms,nz,prod as dprod,qb,rat
ctx.dps=210
Z,O=B(0),B(1)
b=lambda x:B(str(x))
bsum=lambda xs:sum(xs,Z)
bd=lambda x,y:bsum(u*v for u,v in zip(x,y))

@lru_cache(None)
def head():
    return ingress(rat(1,2),rat(-1,3),rat(-1,12),(-1,-1,-1,-1,-1))

def third(t,U,RP,C,f,d,M,t1,t2):
    for q in (U(t),M(t),t-t1,t-t2):guard(q)
    j=f.J();j2=j.J()
    def eq(h):
        e=d(t)*h+f(t)
        V=C(t)*h+j(t)
        K=RP(t)*h/U(t)-j2(t)
        return ((t-t2)*e+V)*K+(t-t2)*V*V
    ec,ep,em=[eq(D(a)) for a in (0,1,-1)]
    aa,bb=(ep+em-2*ec)/2,(ep-em)/2
    h=qb(aa,bb,ec,1)
    guard(h)
    assert 0 in eq(h).v
    return h

def scalar(pts):
    t,s,nu=[D(v,[B(int(i==j)) for j in range(5)]) for i,v in enumerate(pts)]
    ys,hs,U,RP,C,f,d,M,t1,t2,_=head()
    guard(s)
    ys=[*ys,t];hs=[*hs,third(t,U,RP,C,f,d,M,t1,t2)]
    ell=[]
    for i,(y,h) in enumerate(zip(ys,hs)):
        u=U(y)*(1+nu*y)
        guard(u);guard(y)
        ell.append(y*u/(h*dprod(y-z for j,z in enumerate(ys) if i!=j)))
    ms=[dp(ell,[jac(j)(s*y) for y in ys]) for j in range(9)]
    return ys,hs,ms

def der(fs):return Mx([v.ds[:3] for v in fs])
def original(pts):return scalar(pts)[-1][5:8]

def common_root():
    x=json.loads((HERE/"root.json").read_text())
    mid=[b(v) for v in x["center"]];rad=b(x["radius"])
    box=[a+B(0,rad.upper()) for a in mid]
    f0=original(mid);ys,hs,ms=scalar(box);fb=ms[5:8]
    L=der(f0)
    Q0=Mx([[L[i,j].mid() for j in range(3)] for i in range(3)]).inv()
    Q0=Mx([[Q0[i,j].mid() for j in range(3)] for i in range(3)])
    nz(Q0.det())
    E=Mx([[int(i==j) for j in range(3)] for i in range(3)])-Q0*der(fb)
    nr=max(bsum(abs(E[i,j]).upper() for j in range(3)) for i in range(3))
    cz=max(abs(v).upper() for v in Q0*Mx([[v.v] for v in f0]))
    assert nr < b("0.5") and cz < rad/2
    print("Guarded common real root for all three original shifted Jacobi moments;",
          "offset",cz.str(5),"derivative error",nr.str(5),flush=True)
    return box,ys,hs,ms,x["density_brackets"]

def isolate(T,brackets):
    def sign(x):
        nz(x);return 1 if x>0 else -1
    rt=[]
    for l,r in brackets:
        l,r=Q(l),Q(r)
        sl,sr=sign(T(b(l))),sign(T(b(r)))
        assert sl*sr==-1
        while r-l>Q(1,10**53):
            m=(r+l)/2
            sm=sign(T(b(m)))
            if sm==sl:l=m
            else:r=m
        assert sign(T(b(l)))*sign(T(b(r)))==-1
        L,R=b(l),b(r)
        y=(L+R)/2+B(0,((R-L)/2).upper())
        nz(T.derivative()(y))
        rt.append(y)
    assert all(rt[i]<rt[i+1] for i in range(3))
    return rt

def literal(T3):
    ys,hs,U,RP,C,f,d,M,t1,t2,data=head()
    R,G,H,A,P,G0,Clo,Rlo,lam,v,w,hv,hw=data
    YY=[*R,v,w,t1,t2,D(T3)]
    gg=[*G,*[D(0)]*5]
    hh=[*H,hv,hw,hs[-2],hs[-1],third(D(T3),U,RP,C,f,d,M,t1,t2)]
    A=[row.copy()+[D(0)]*5 for row in A]
    ff=[[y**k for y in YY] for k in range(6)]+[gg,hh,[y*h for y,h in zip(YY,hh)],
        [y**6 for y in YY],[y*y*h for y,h in zip(YY,hh)],[y**3*h for y,h in zip(YY,hh)]]
    def low(y,g,h):
        return [y,y*y/2,y**3/3+g,y**4/4+rat(3,2)*g+lam*h,
                y**5/5+rat(9,5)*g+P(y)*h,y**6/6+2*g+Clo(y)*h,g/2+h,G0(y)*h,Rlo(y)*h]
    def solve(i,idx,res):
        F=Mx([[z.v for z in ff[j][:i+1]] for j in idx])
        nz(F.det())
        sol=F.solve(Mx([[res[k].v] for k in idx]))
        return [D(v) for v in sol]+[D(0)]*(10-i)
    for i in (6,7):
        A.append(solve(i,range(i+1),low(YY[i],gg[i],hh[i])))
    ix=list(range(2,8))
    D0,S0,T0=(
        fit([YY[i] for i in ix],[(dp(A[i],ff[j])-bg(YY[i],gg[i]))/hh[i] for i in ix])
        for j,bg in [(9,lambda y,g:y**7/7+rat(15,7)*g),(10,lambda y,g:D(0)),(11,lambda y,g:D(0))]
    )
    L6=hull(ys[:6]);mu=U[1]
    Dhi,Shi,Thi=[(U*p-mu*L6*p[5]).cut(5) for p in (D0,S0,T0)]
    def target(y0,g0,h0):
        y,g,h=map(D,(y0,g0,h0))
        return [v.v for v in low(y,g,h)+[y**7/7+rat(15,7)*g+h*Dhi(y)/U(y),h*Shi(y)/U(y),h*Thi(y)/U(y)]]
    base=(0,1,2,3,4,5,9,6)
    mark=(7,8,10,11)
    for i in (8,9,10):
        out=[D(v) for v in target(YY[i],gg[i],hh[i])]
        for cols in combinations(mark,i-7):
            try:
                A.append(solve(i,base+cols,out))
                break
            except ValueError:pass
        else: raise ValueError("no actual leading physical pivot")
    for i,row in enumerate(A):
        assert all(0 in dp(row,ft).v-tr for ft,tr in zip(ff,target(YY[i],gg[i],hh[i])))
        assert all(t.v.is_zero() for t in row[i+1:])
    assert 0 in A[9][9].v
    return (*[[q.v for q in seq] for seq in (YY,gg,hh)],
            [[v.v for v in rr] for rr in A],target,U)

def build():
    box,yy,hh,ms,brackets=common_root()
    t,s,nu=box
    jp=lambda j:Apoly([v.v for v in jac(j).c])
    T=sum((jp(j)*(ms[j].v/(s**7*norms(j).v)) for j in range(5)),Apoly([0]))
    gamma=nz(T[4])
    tau=nz(-ms[8].v/(s**7*nz(jp(8)[8])*gamma))
    roots=isolate(T,brackets)
    print("Four separated simple real filler roots:",[q.str(14) for q in roots])
    full=[Z,*[s*y.v for y in yy],*roots[:2],O,*roots[2:]]
    assert len(full)==15
    for i,x in enumerate(full):
        for y in full[:i]:nz(x-y)
    hp=lambda ss:Apoly.from_roots(ss)
    Ms=[hp([y for j,y in enumerate(full) if i!=j]).integral()(O)
        for i in range(15)]
    Ws=[nz((m+tau)/prod((nz(x-y) for j,y in enumerate(full) if j!=i),start=O))
        for i,(x,m) in enumerate(zip(full,Ms))]
    ys,g,h,Ahat,target,U0=literal(t)
    U=lambda v:nz(U0(D(v)).v*(1+nu*v))
    exact_h=lambda i:nz(-full[i]*U(full[i]/s)/(gamma*nz(Ms[i]+tau)))
    for i,y in enumerate(hh,1):
        assert 0 in exact_h(i)-y.v
    ys += [full[i]/s for i in (10,11)]
    g += [Z,Z]
    h += [exact_h(i) for i in (10,11)]
    # 0,1,r,u,1,z,v,w,t1,t2,t3,first filler,second filler.
    wr=[Ws[i] if i!=1 else Ws[1]/2 for i in (0,1,2,3,1,4,5,6,7,8,9,10,11)]
    assert len(ys)==len(g)==len(h)==len(wr)==13
    ff=[[y**k for y in ys] for k in range(6)]+[g,h,[y*a for y,a in zip(ys,h)],
        [y**6 for y in ys],[y*y*a for y,a in zip(ys,h)],[y**3*a for y,a in zip(ys,h)]]
    Ahat=[rr+[Z,Z] for rr in Ahat]
    F=Mx([f[:12] for f in ff])
    nz(F.det())
    for i in (11,12):
        vals=target(ys[i],g[i],h[i])
        Ahat.append(list(F.solve(Mx([[x] for x in vals])))+[Z])
    assert all(0 in bd(rr,ft)-v for i,rr in enumerate(Ahat)
               for ft,v in zip(ff,target(ys[i],g[i],h[i])))
    assert all(rr[j].is_zero() for i,rr in enumerate(Ahat) for j in range(i+1,13))
    # Actual triangular old/new assembly and one-column Hermite restoration.
    a,aa=1-roots[2],1-roots[3]
    ca=hp([Z,a,aa]);fv=ca*ca;sig=fv.derivative()
    clocks=[1-s*y for y in ys]
    Ra=[[s*wr[j]*Ahat[j][i]/nz(wr[i]) for j in range(13)] for i in range(13)]
    sv=[sig(x) for x in clocks]
    k=nz(sv[-1])
    for i,row in enumerate(Ra):row[-1]+=(fv(clocks[i])-bd(row,sv))/k
    assert all(0 in bd(row,sv)-fv(x) for row,x in zip(Ra,clocks))
    for i in range(13):
        re=[wr[j]*Ra[j][i]/(s*nz(wr[i])) for j in range(13)]
        assert all(0 in bd(re,ft)-v for ft,v in zip(ff,target(ys[i],g[i],h[i])))
    bank=json.loads((OLD/"generic-eight.json").read_text())
    ratio=aa/nz(a)
    def cp(v):
        num,den=map(Apoly,v)
        return num(ratio)/nz(den(ratio))
    A=[[a*cp(v) for v in r]+[Z]*13 for r in bank["A"]]
    old_clock=[a*cp(v) for v in bank["c"]]
    DD=[[cp(v)/a**j for v in rr] for j,rr in enumerate(bank["D"])]
    Ra=[row[::-1] for row in Ra[::-1]]
    clocks.reverse();wr.reverse()
    for x,row in zip(clocks,Ra):
        old_coeff=[x**(j+1)/(j+1)-bd(row,[z**j for z in clocks]) for j in range(6)]
        A.append([bd(old_coeff,col) for col in zip(*DD)]+row)
    weights=[Ws[12],Z,Z,Z,Z,Ws[13],Z,Ws[14]]+wr
    c=old_clock+clocks
    assert len(A)==len(weights)==len(c)==21
    assert sum(0 not in w for w in weights)==16
    assert all(A[i][j].is_zero() for i in range(21) for j in range(i+1,21))
    assert all(0 in bsum(row)-q for row,q in zip(A,c))
    assert all(0 in bd(weights,[q**j for q in c])-O/(j+1) for j in range(14))
    bush=nz(15*bd(weights,[x**14 for x in c])-1)
    assert 0 in bush-15*tau
    print("21 actual lower triangular rows, 16 live weights, and 156 exact restored reverse reads.")
    print("Strict normalized order-fifteen bush:",bush.str(20),flush=True)
    return A,weights

@lru_cache(None)
def parts(n,m=1):
    return [()] if not n else [(j,*v) for j in range(m,n+1) for v in parts(n-j,j)]

def trees(A,w):
    ids=[[]];columns=[];dens=[]
    for n in range(1,15):
        ids.append([])
        for p in parts(n-1):
            for G in product(*[combinations_with_replacement(ids[j],p.count(j)) for j in sorted(set(p))]):
                t=tuple(i for q in G for i in q)
                x=[O]*21
                for j in t:x=[a*d for a,d in zip(x,columns[j])]
                density=n*prod(dens[j] for j in t)
                assert 0 in density*bd(w,x)-1,(n,t)
                ids[n].append(len(dens));dens.append(density)
                columns.append([bd(row,x) for row in A] if n<14 else None)
        print("Literal rooted order",n,"enclosures:",len(ids[n]),flush=True)
    assert len(dens)==53272
    print("All 53,272 original weighted rooted conditions independently enclosed.")

if __name__=="__main__":
    ans=build()
    if "--all-trees" in sys.argv:trees(*ans)
