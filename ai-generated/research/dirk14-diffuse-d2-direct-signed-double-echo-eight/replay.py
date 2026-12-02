#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType,SimpleNamespace
import runpy
from flint import arb,arb_mat,arb_poly,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-double-echo-level"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="844ddeea0e3db36ba21c319a2a2134f80aa3f3c2a1c74bfad5ede32b0b8b31c6"
for l in M.read_text().splitlines():
    d,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==d
with redirect_stdout(StringIO()) as capture:
    L=runpy.run_path(str(D/"replay.py"))
assert capture.getvalue()==(D/"expected.txt").read_text()
for n in ("W","v","B","I","Z","X","nz","hull","root","sn","ap","wb","dot","wm","mom",
          "t","r","e","Ue","F6","P","Q2","J","z6","g0","C","Dz","qeff"):
    globals()[n]=L[n]
ctx.dps=355
q0,q1=ap(C),ap(Dz)
yy,gg=list(map(wb,z6)),list(map(wb,g0))
Ye,Ee,GG0,PP=ap(J),ap(Ue),ap(r),[ap(p)for p in v["ps"]]
Lv=ap(F6)
mu=lambda n:Q(1,(n+2)*(n+3))
def jac(n):
    M=[[mu(i+j)for j in range(n)]+[-mu(i+n)]for i in range(n)]
    for i in range(n):
        d=M[i][i];M[i]=[a/d for a in M[i]]
        for j in range(n):
            if i!=j:M[j]=[a-M[j][i]*b for a,b in zip(M[j],M[i])]
    arr=[v[-1]for v in M]+[Q(1)]
    assert all(sum(a*mu(j+i)for j,a in enumerate(arr))==0 for i in range(n))
    S=sum(a*b*mu(i+j)for i,a in enumerate(arr)for j,b in enumerate(arr))
    assert S>0
    return arb_poly(list(map(B,arr))),B(S)
JK=[jac(j)for j in range(7)]
J6=JK[-1][0]
def echo(s):
    p=q0-s*q1
    lead=nz(p[2])
    ds=p[1]**2-4*p[0]*lead
    assert ds>0
    lo,hi=sorted([(-p[1]-ds.sqrt())/(2*lead),(-p[1]+ds.sqrt())/(2*lead)],key=lambda x:float(x.mid()))
    hs=[]
    for x in (lo,hi):
        assert 0 in p(x)
        nz(q1(x));nz(p.derivative()(x));nz(1+s*x);nz(Ee(x))
        hs.append(nz(Ye(x)/Ee(x)))
    return [*yy,hi,lo],[*gg,hs[1],hs[0]]
def epoly(s,y,g):
    F=hull(y[1:])
    c=[z*(1+s*z)/(nz(F.derivative()(z))*nz(f))for z,f in zip(y[1:],g[1:])]
    return arb_poly([J6[j]*dot(c,[z**j for z in y[1:]])for j in range(7)])
def tpoly(s,eta,y,g):
    xx=[eta*z for z in y];HH=hull(xx[1:]);H1=HH.derivative()
    c=[-x*(1+s*z)/(nz(h)*nz(H1(x)))for x,z,h in zip(xx[1:],y[1:],g[1:])]
    js=[dot(c,[p(x)for x in xx[1:]])/m for p,m in JK]
    T=sum((p*a for (p,_),a in zip(JK[:6],js[:6])),arb_poly())
    return T,xx,HH,js[6]
def orient(a,b):
    F=((X-1)*(X-a)*(X-b))**2
    jf=F.integral()
    K=lambda x:-(1-x)*J6(x)/7
    return K(b)*(jf(a)-jf(1))-K(a)*(jf(b)-jf(1))
def point(s,which):
    assert which in (0,1)
    etubs=((".1946",".1949"),(".1989",".1997"))
    atubs=((".0575",".0580"),(".0735",".077"))
    btubs=((".2405",".2412"),(".549",".551"))
    y,g=echo(s)
    ep=epoly(s,y,g)
    eta=root(ep,*etubs[which],Q("1e-103"))
    T,xx,HH,top=tpoly(s,eta,y,g)
    a=root(T,*atubs[which],Q("1e-78"))
    b=root(T,*btubs[which],Q("1e-78"))
    return SimpleNamespace(s=s,y=y,g=g,eta=eta,ep=ep,T=T,xx=xx,HH=HH,top=top,a=a,b=b,ori=orient(a,b),etaT=etubs[which],aT=atubs[which],bT=btubs[which])
def tube(p,m,w,l,r):
    v=m+arb(0,B(w).upper())
    assert B(l)<v.lower() and v.upper()<B(r)
    assert sn(p(v.lower()))*sn(p(v.upper()))==-1,(v,p(v.lower()),p(v.upper()))
    nz(p.derivative()(v))
    return v
def eq(c):
    assert 0 in c and abs(c)<B("1e-11"),c
seeds=[
    ("-.8780349380522119559377061775057329545538808757835277771936166",
         [(".5476",".5478"),(".7623",".7625"),(".9242",".9243")],("1.1223","1.1225"),".006"),
    ("-.7960871175611430285044071231326371268841752007993429005462247",
         [(".2531",".2534"),(".7634",".7637"),(".9245",".9247")],("1.4981","1.4983"),".0095"),
]
Y=arb_poly([0,1])
H,S,Qa=map(ap,[v["H"],v["S0"],Q2])
L5=ap(F6.exquo(t))
Cq=wb(qeff)
r6=Y**6-Lv
Jr6=r6.integral()
Pr6=sum((r6[j]*p for j,p in enumerate(PP)),arb_poly())
donors=[[x**j for x in yy]for j in range(6)]
old0=W["o"]
J5=JK[5][0]
for i,(s0,boxes,zt,gap) in enumerate(seeds):
    c=Q(s0);rw=Q("1e-56")
    l,r=c-rw,c+rw
    p=point(B(c),i)
    assert sn(point(B(l),i).ori)*sn(point(B(r),i).ori)==-1
    s=B(l).union(B(r))
    y,g=echo(s)
    ep=epoly(s,y,g)
    nz(ep[6]);assert ep.degree()==6
    eta=tube(ep,p.eta,"1e-43",*p.etaT)
    T,xx,HH,sur=tpoly(s,eta,y,g)
    assert T.degree()==5
    eq(sur)
    a=tube(T,p.a,"1e-28",*p.aT);b=tube(T,p.b,"1e-28",*p.bT)
    ff=[tube(T,root(p.T,*f,Q("1e-76")),"1e-28",*f)for f in boxes]
    eq(orient(a,b));nz(J6(b));nz(J5(a)*J6(b)-J5(b)*J6(a))
    mat=arb_mat([[J5(x),J6(x)]for x in (a,b)])
    j7=jac(7)[0]
    c5,c6=mat.solve(arb_mat([[-j7(x)]for x in (a,b)]))
    s6,rm=W["divmon"](j7+c6*J6+c5*J5,(X-a)*(X-b))
    for q in rm:eq(q)
    eq(mom((X*s6).integral()*((X-1)*(X-a)*(X-b))**2))
    K=I/nz(T[5])
    Xall=[*xx,I,b,a,*ff];assert len(Xall)==14
    for j,x in enumerate(Xall):
        nz(1+s*x/eta)
        for z in Xall[:j]:assert abs(x-z)>B(gap),(i,x,z,abs(x-z))
    om=hull(Xall)
    for c in (om+K*X*(1-X)*HH*T).coeffs():eq(c)
    Iv=[nz(mom(hull(Xall[:j]+Xall[j+1:])))for j in range(14)]
    w=[q/nz(om.derivative()(x))for q,x in zip(Iv,Xall)]
    assert all(abs(x)>B("1e-10")for x in w)
    gAll=[Z if j in (0,8,9)else nz(K*x*(1+s*x/eta)/Iv[j])for j,x in enumerate(Xall)]
    assert sum(j not in (0,8,9)for j in range(14))==11
    for j in range(8):eq(gAll[j]-g[j])
    for j in (*range(1,8),*range(10,14)):
        eq(Iv[j]*gAll[j]-K*Xall[j]*(1+s*Xall[j]/eta))
    for j in range(14):eq(dot(w,[x**j for x in Xall])-I/(j+1))
    df=nz(dot(w,[x**14 for x in Xall])-I/15)
    eq(df-K*wm(HH*T))
    dl,dh=[("-2.784e-8","-2.782e-8"),("-2.244e-8","-2.242e-8")][i]
    assert B(dl)<df<B(dh)
    print("Fourteen live scalar masses, eleven affine contacts and strict size-fifteen scalar failure.")
    scalar=lambda y,g:[y**(j+1)/(j+1)+g*p(y)for j,p in enumerate(PP)]
    mark=lambda y:[H(y),S(y),Qa(y)-s*Cq*L5(y)/nz(1+s*y)]
    rows=[[wb(t)for t in row]for row in v["A"][:6]]
    for t0,g0 in zip(y[6:],g[6:]):
        rv=arb_mat(donors).solve(arb_mat([[q]for q in scalar(t0,g0)]))
        rows.append(list(rv)+[Z]*(len(rows)-5))
    assert rows[6][6]==rows[7][6]==rows[7][7]==0
    raw=[[eta*w[i]*u/nz(w[j])for j,u in enumerate(row)]+[Z]*(7-i)for i,row in enumerate(rows)]
    for i,t0 in enumerate(y):
        assert len(raw[i])==8 and all(z==0 for z in raw[i][i+1:])
        for j,z in enumerate(scalar(t0,g[i])):
            eq(dot(raw[i],[w0*t**j for w0,t in zip(w[:8],y)])/eta-w[i]*z)
        # The released scalar-six output is assigned by its true row.
        sixt=dot(rows[i],[t**6 for t in y[:i+1]]) if i<6 else Jr6(t0)+g[i]*Pr6(t0)
        eq(dot(raw[i],[w0*t**6 for w0,t in zip(w[:8],y)])/eta-w[i]*sixt)
        for j,z in enumerate(mark(t0)):
            eq(dot(raw[i],[w0*g0*t**j for w0,g0,t in zip(w[:8],g,y)])/eta-w[i]*g[i]*z)
    print("True original 56 scalar and 24 marked reads after causal exact zero-self echoes.")
    def oldroot(f,l,r,n):
        assert (l,r)==("1.54","1.555")
        return root(f,*zt,Q("1e-24"))
    old=FunctionType(old0["old_guard"].__code__,{**old0["old_guard"].__globals__,"root":oldroot})
    sc=nz(I-b)
    assert B(zt[0])<old((I-a)/sc,sc,[*xx[1:],*ff])<B(zt[1])
    print("Strict old orientation and live paired primitive/rank, old 72 components and 200 rooted profiles and restore divisors.")
print("Two distinct real, scalar-attached oriented eight-row prefixes; neither is an ordinary-order tableau.")
