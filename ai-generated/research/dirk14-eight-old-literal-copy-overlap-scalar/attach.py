"""Exact scalar attachment to seven literal reverse rows, with outward guards."""
import json
import sys
from pathlib import Path
from math import prod
import sympy as S
from flint import arb as B, arb_poly as P, ctx

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"dirk14-eight-old-literal-copy-overlap-seven"))
from replay import exact_prefix

ctx.dps=120
q=S.Rational
y=S.Symbol("t")
Q=S.QQ
E=lambda a:B(str(a))
one=B(1)
X=P([0,1])
hull=P.from_roots

def nz(x):
    assert 0 not in x,x
    return x

def bounds(f,a,b,width=q(1,10**60)):
    sign=lambda x:1 if x>0 else -1 if x<0 else 0
    sa,sb=sign(f(a)),sign(f(b))
    assert sa*sb==-1,(sa,sb,a,b)
    while b-a>width:
        c=(a+b)/2
        sc=sign(f(c))
        assert sc!=0,(a,b)
        if sa==sc:a=c
        else:b=c
    return a,b

def ball(a,b):
    return E((a+b)/2)+B(0,E((b-a)/2).upper())

def main():
    yy,hh,rows,red=exact_prefix()
    F=lambda x:315*x*x-46762*x+78708
    lo,hi=bounds(F,q(170269,100000),q(170271,100000),q(1,10**98))
    yt=ball(lo,hi)
    def ev(expr):
        out=B(0)
        for t in S.Poly(red(expr),y,domain=Q).all_coeffs():
            out=out*yt+E(t)
        return out
    # The exterior overlap is X=-1; its old forward clock is c=2.
    s=q(-1)
    labels=[red(s*v) for v in yy[2:]]
    hs=hh[2:]
    assert len(labels)==5
    xx=[ev(v) for v in labels]
    assert all(x<-1 for x in xx)
    dy=[red(prod(red(x-z) for j,z in enumerate(labels) if j!=i))
        for i,x in enumerate(labels)]
    mm=[red(-labels[i]/(hs[i]*dy[i])) for i in range(5)]
    arr=[red(sum(w*x**j for w,x in zip(mm,labels))) for j in range(5)]
    mu=lambda j:q(1,j+2)-q(1,j+4)
    Gram=lambda n:S.Matrix(n,n,lambda j,k:mu(j+k))
    coeff=Gram(5).inv()*S.Matrix(arr)
    j6=list(Gram(6).inv()*S.Matrix([-mu(j+6) for j in range(6)]))+[S.S.One]
    gamma=10**26
    T=[red(coeff[i]+gamma*j6[i]) if i<5 else gamma*j6[i] for i in range(7)]
    assert T[-1]==gamma
    for j in range(5):
        assert red(sum(a*mu(i+j) for i,a in enumerate(T))-arr[j])==0
    J6=S.Poly.from_list(j6[::-1],y,domain=Q)
    assert all(sum(a*mu(i+j) for i,a in enumerate(j6))==0 for j in range(6))
    # Derive candidate brackets by exact isolation of the reference Jacobi
    # polynomial; prove signs for the actual moving density T separately.
    Tball=P([ev(a)/gamma for a in T])
    hints=J6.intervals(eps=q(1,10**5))
    assert len(hints)==6 and all(m==1 for _,m in hints)
    roots=[]
    for (a,b),_ in hints:
        a,b=a-q(1,10**4),b+q(1,10**4)
        assert 0<a<b<1
        a,b=bounds(lambda u:Tball(E(u)),a,b,q(1,10**68))
        w=ball(a,b)
        nz(Tball.derivative()(w))
        roots.append(w)
    assert all(a<b for a,b in zip(roots,roots[1:]))
    oldx=roots[0]
    a1=1-E(s)
    a2=1-oldx
    r=nz(a2/a1)
    for w in [r,r+1,r-1,3*r-2,16*r-5,5*r*r-5*r+1,32*r*r-32*r+7]:
        nz(w)
    ref=[B(0),B(1),E(s),*xx,*roots]
    assert len(ref)==14
    for i,w in enumerate(ref):
        for u in ref[:i]:nz(w-u)
    mass=[]
    for i,w in enumerate(ref):
        ys=[u for j,u in enumerate(ref) if i!=j]
        v=nz(hull(ys).integral()(one))
        mass.append(nz(v/prod(nz(w-u) for u in ys)))
    assert all(0 in sum(w*x**j for w,x in zip(mass,ref))-one/(j+1) for j in range(14))
    # Replays the exact measure-to-weight shape identity on all assigned
    # off-copy rows. The equality itself follows from the five exact moments.
    Bh=hull([B(1),E(s),oldx])
    rest=[*xx,*roots[1:]]
    K=hull(rest)
    for i,w in enumerate(xx):
        assert 0 in mass[3+i]*ev(hs[i])*gamma*Bh(w)*K.derivative()(w)-1
    for w in roots[1:]:
        nz(Bh(w)*K.derivative()(w))
    forwardB=hull([B(0),a1,a2]);sigma=(forwardB*forwardB).derivative()
    div=nz(sigma(1-roots[-1]))
    split=nz(mass[2]/2)
    # Independently enclose the original literal old bank and both copy laws.
    data=json.loads((HERE.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    def rat(pair):
        p,q=map(P,pair)
        return p(r)/nz(q(r))
    A=[[a1*rat(pair) for pair in row] for row in data["A"]]
    D=[[rat(pair)/a1**j for pair in row] for j,row in enumerate(data["D"])]
    co=[a1*rat(v) for v in data["c"]]
    assert all(A[i][j].is_zero() for i in range(8) for j in range(i+1,8))
    assert all(0 in sum(row)-c for row,c in zip(A,co))
    for i in [0,5,7]:
        for j in range(8):
            assert 0 in sum(D[k][j]*co[i]**k for k in range(6))-int(i==j)
            assert 0 in sum(D[k][j]*co[i]**(k+1)/(k+1) for k in range(6))-A[i][j]
    print("Exact five weighted moments; selected degree-six density for the positive reference weight has six simple guarded real roots.")
    print("Density roots",*[x.str(12) for x in roots])
    print("Fourteen scalar labels, exact P13, fifteen live physical weights after old/new overlap split.")
    print("Old bank scale a=2, ratio",r.str(12),"literal copies checked; earliest restore divisor",div.str(12))
    print("All five earned assigned amplitudes bind to the same scalar weight shape; remaining reverse rows unsolved.")
if __name__=="__main__":
    main()
