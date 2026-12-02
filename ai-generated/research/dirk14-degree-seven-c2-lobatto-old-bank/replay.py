#!/usr/bin/env python3
"""Exact old literal head, and three genuine new pure rows at Lobatto sites."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from flint import arb, fmpq, ctx
from sympy import Poly, jacobi, symbols, integrate, expand
ctx.prec=288
A=lambda x:arb(fmpq(str(F(str(x)))))
root=Path(__file__).resolve().parents[1]
old=root/"dirk14-degree-seven-c2-two-anchor-twelve-old-fixture"
assert sha256((old/"SHA256SUMS").read_bytes()).hexdigest()=="e225a06e53cfe2462457dc91228ff4dd9addabc204bd33a3520e0d345a4efc39"
spec=spec_from_file_location("old",old/"replay.py")
mod=module_from_spec(spec); spec.loader.exec_module(mod)
t=symbols("t")
J6=Poly(jacobi(6,1,1,2*t-1),t).monic()
def live(v):
    return v>0 or v<0
def sgn(v):
    return (1 if v>0 else -1 if v<0 else 0)
def ev(P,x):
    v=A(0)
    for a in P.all_coeffs():v=v*x+A(a)
    return v
def bisection(a,b):
    sa,sb=sgn(ev(J6,A(a))),sgn(ev(J6,A(b)))
    assert sa*sb==-1
    for i in range(104):
        m=(a+b)/2
        ss=sgn(ev(J6,A(m))); assert ss
        if ss==sa:a=m
        else:b=m
    x=arb(A((a+b)/2),A((b-a)/2))
    assert live(ev(J6.diff(),x))
    return x
def cast(x):
    y=A(0); s=A(14).sqrt()
    for p in x.to_list():y=y*s+A(p)
    return y
def sm(xs):
    return sum(xs,A(0))
def solve(M, rhs=None):
    U=[row[:]+([v] if rhs is not None else [])
       for row,v in zip(M,rhs if rhs is not None else [0]*len(M))]
    for k in range(len(M)):
        ps=[j for j in range(k,len(M)) if live(U[j][k])]
        assert ps
        i=ps[0]; U[i],U[k]=U[k],U[i]
        p=U[k][k]; U[k]=[z/p for z in U[k]]
        for j in range(k+1,len(M)):
            a=U[j][k]
            U[j]=[v-a*u for u,v in zip(U[k],U[j])]
    if rhs is None:return
    x=[A(0)]*len(M)
    for k in range(len(M)-1,-1,-1):
        x[k]=U[k][-1]-sm(a*b for a,b in zip(U[k][k+1:-1],x[k+1:]))
    return x

def fixture():
    d=mod.fixture()
    old9=dict(d)
    for k in ("X","rows","h","qv"): old9[k]=d[k][:9]
    old9["pure"]=(1,8)
    assert mod.census(old9)==85
    c=old9["X"]; w=old9["rows"]; h=old9["h"]; q=old9["qv"]
    for j in (0,7):
        assert mod.dot(w[j],[u**6 for u in c])==c[j]**7/mod.co(7)
        assert all(mod.dot(w[j],v)==mod.Z for v in
            (h,[x*y for x,y in zip(c,h)],q,[x*y for x,y in zip(c,q)]))
    assert all(q[i] for i in (3,4,5,6,8)) and h[1] and h[2]
    assert all(c[i]!=c[j] for i in (3,4,5,6,8) for j in (3,4,5,6,8) if i!=j)
    print("First nine literal rows checked exactly through rooted size seven; actual endpoint sixth defects zero.")
    allnodes=[bisection(F(a,1000),F(b,1000))
              for a,b in ((63,65),(203,205),(394,397),(603,606),(794,798),(934,938))]
    assert all(integrate(expand(t**k*t*(1-t)*J6.as_expr()),(t,0,1))==0 for k in range(6))
    assert J6.as_expr().subs(t,1-t).expand()==J6.as_expr()
    for i in range(6):
        assert (allnodes[i]+allnodes[-1-i]-A(1)).contains(0)
    chosen=[allnodes[i]for i in (0,2,4)]
    srcinds=[0,3,4,5,6,7,8]
    X=list(map(cast,c))
    h=list(map(cast,h)); q=list(map(cast,q))
    rows=[list(map(cast,row))for row in w]
    def iadd(y,target=None,target7=None):
        assert all(live(y-z) for z in X)
        ids=srcinds+([9] if target is not None else [])+([10] if target7 is not None else [])
        clk=[X[i]for i in ids]+[y]
        marks=[q[i]for i in ids]+[A(0)]
        cols=[[u**j for u in clk]for j in range(6)]+[marks,[u*a for u,a in zip(clk,marks)]]
        rhs=[y**(j+1)/(j+1)for j in range(6)]+[A(0),A(0)]
        if target is not None:
            cols.append([u**6 for u in clk]); rhs.append(y**7/7+target)
        if target7 is not None:
            cols.append([u**7 for u in clk]); rhs.append(y**8/8+target7)
        w=solve(cols,rhs)
        assert live(w[-1])
        for v,z in zip(cols,rhs):
            rr=sm(a*b for a,b in zip(v,w))-z
            assert rr.contains(0) and rr.rad()<A("1e-12")
        rho=sm(a*u**6 for a,u in zip(w,clk))-y**7/7
        assert live(rho)
        rho7=sm(a*u**7 for a,u in zip(w,clk))-y**8/8
        yrow=[A(0)]*(len(X)+1)
        for i,wi in zip(ids+[len(X)],w):yrow[i]=wi
        if target is not None:assert live(yrow[9])
        if target7 is not None:assert live(yrow[10])
        rows.append(yrow); X.append(y); h.append(A(0)); q.append(A(0))
        return rho,rho7
    def mul(P,Q):
        R=[A(0)]*(len(P)+len(Q)-1)
        for i,a in enumerate(P):
            for j,b in enumerate(Q):R[i+j]+=a*b
        return R
    nodes=[A(0)]+allnodes+[A(1)]
    def factor(xs):
        P=[A(1)]
        for x in xs:P=mul(P,[-x,A(1)])
        return P
    mass=[]; deriv=[]
    for j,x in enumerate(nodes):
        others=[v for i,v in enumerate(nodes) if i!=j]
        den=A(1)
        for y in others:den*=x-y
        assert live(den)
        pol=factor(others)
        beta=sm(a/(i+1) for i,a in enumerate(pol))/den
        assert beta>0
        mass.append(beta); deriv.append(den)
    # Reflected old proper clocks are the opposite-root indices in nodes.
    ix=[6-i for i in (0,2,4)]
    qmass=[mass[i]*deriv[i] for i in ix]
    assert all(live(v) for v in qmass)
    hs=[iadd(chosen[0])]
    amp=hs[0][0]*qmass[0]
    assert live(amp)
    hs.append(iadd(chosen[1],amp/qmass[1]))
    vals=[u[1]*v for u,v in zip(hs,qmass)]
    slope=(vals[1]-vals[0])/(nodes[ix[1]]-nodes[ix[0]])
    lin=lambda u:vals[0]+slope*(u-nodes[ix[0]])
    hs.append(iadd(chosen[2],amp/qmass[2],lin(nodes[ix[2]])/qmass[2]))
    for i,((rho6,rho7),j) in enumerate(zip(hs,ix)):
        err=rho6*qmass[i]-amp
        err7=rho7*qmass[i]-lin(nodes[j])
        assert all(e.contains(0) and e.rad()<A("1e-12") for e in (err,err7))
    for i in range(8):
        err=sm(w*x**i for w,x in zip(mass,nodes))-A(1)/(i+1)
        assert err.contains(0) and err.rad()<A("1e-12")
    assert list(map(len,rows))==list(range(1,13))
    assert all(live(a-b)for i,a in enumerate(X)for j,b in enumerate(X[i+1:],i+1)
               if (i,j)!=(6,7))
    solve([[x**k for k in range(8)]+[u,x*u,v,x*v]for x,u,v in zip(X,h,q)])
    print("Three real interior Lobatto copy clocks, actual 8/9/10 pivots, live common weighted-sixth ratio and affine weighted-seventh ratio.")
    print("Actual square degree-seven decoder live, with original low-profile clock-padded ranks 5,6,7.")
    return locals()
if __name__=="__main__":
    fixture()
