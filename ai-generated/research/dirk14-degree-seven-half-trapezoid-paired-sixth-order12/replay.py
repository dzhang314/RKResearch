#!/usr/bin/env python3
"""An actual paired-sixth-print rational 20-stage ordinary DIRK construction."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import prod
from pathlib import Path
from sys import argv
from flint import fmpq
from sympy import Matrix, Poly, QQ, Rational as Q

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-paired-sixth-print-old"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "30f2a6bd64efdb975e282fd146bf1490cb7bc4b878516dc20fea622ce0419935"
)
spec=spec_from_file_location("paired_sixth_old",base/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)
prior=old.prior
t=old.t
O,Z=Q(1),Q(0)
eta=old.eta
dot=prior.dot


def hull(nodes):
    p=Poly(1,t,domain=QQ)
    for x in nodes:
        p*=Poly(t-x,t,domain=QQ)
    return p


def J(p,k=0):
    return (p*Poly(t**k,t,domain=QQ)).integrate().eval(1)


def powers(x,j):
    return [u**j for u in x]


def times(a,b):
    return [u*v for u,v in zip(a,b)]


def vec(x):
    return Matrix(list(x))


def trans(F):
    return Matrix(F).T


def solve(F,rhs):
    M=Matrix(F)
    v=M.inv()*vec(rhs)
    assert M*v==vec(rhs)
    return list(v)


def pad(a,n):
    assert len(a)<=n
    return list(a)+[Z]*(n-len(a))


def complete(basis, pinned):
    """Choose only free coordinates after the genuine chronological pins."""
    free=[i for i in range(len(basis[0])) if i not in pinned]
    rhs=[-sum(p[j]*v for j,v in pinned.items()) for p in basis]
    for inds in combinations(free,len(basis)):
        F=[[p[i]for i in inds]for p in basis]
        if Matrix(F).det():
            a=[pinned.get(i,Z)for i in range(len(basis[0]))]
            for i,v in zip(inds,solve(F,rhs)):
                a[i]=v
            assert all(dot(v,a)==0 for v in basis)
            return a
    raise AssertionError("no true free-coordinate pivot")


def literal():
    e=old.fixture(Q(2,5))
    scale=Q(4,5)
    c,h,g=([scale**j*v for v in e[k]] for k,j in (("c",1),("h",3),("g",5)))
    A=[[scale*v for v in row]for row in e["A"]]
    pure=e["pure"]
    B=hull([1-c[i] for i in pure])
    D=trans(prior.columns(c,h,g,d=7)).inv()[:8,:]
    d=times(powers(c,3),h)
    rho=old.print6(c,A)
    dd=D*vec(d)
    assert dd[-1]
    assert [rho[i]for i in pure]==[scale**7*e["rho"][i]for i in pure]
    assert all(dot(A[i],d)==eta*rho[i] for i in pure)
    X=[Q(j,7) for j in range(7)]
    V=B*hull(X)
    div=J(V)
    assert div
    X.append(J(V,1)/div)
    U=V*Poly(t-X[-1],t,domain=QQ)
    assert J(U)==0
    sites=[1-c[i]for i in pure]+X
    assert len(set(sites))==13 and X[0]==0 and all(X[1:])
    masses=[J(U.exquo(Poly(t-x,t,domain=QQ)))/U.diff().eval(x) for x in sites]
    assert all(masses)
    assert all(dot(masses,powers(sites,j))==Q(1,j+1) for j in range(14))
    wo=[Z]*12
    for i,w in zip(pure,masses[:5]):
        wo[i]=w
    w=masses[5:]
    print("Exact rational thirteen-site quadrature through degree thirteen, all physical measured weights live.",flush=True)

    ph=[1-x for x in X]
    E=trans([powers(ph,j) for j in range(8)])
    EJ=trans([[x**(j+1)/Q(j+1) for x in ph] for j in range(8)])
    u=list(E*dd)
    v=list(E*D*vec(times(c,d)))
    T6=list(E*D*vec(rho))
    assert Matrix([u,v]).rank()==2
    # k6 at the true reverse origin is zero; all seven remaining values
    # solve the original complete moments, not a polynomial surrogate.
    coeff=[[w[i]*X[i]**j for i in range(1,8)] for j in range(7)]
    rhs=[-dot(wo,times(powers([1-z for z in c],j),rho))for j in range(7)]
    k6=[Z]+solve(coeff,rhs)
    R=[a-b for a,b in zip(k6,T6)]
    XR=times(X,R)
    L=[u,v,R]
    assert Matrix(L).rank()==3
    BP=lambda j:[B.eval(x)*x**j for x in X]
    assert Matrix([BP(j)[1:] for j in range(3)]+[R[1:]]).rank()==4
    # Actual H covers Z9's scalar, R, XR tests before any future taps.
    H=complete([BP(j)for j in range(4)]+[R,XR],
               {0:Z,1:w[1]*X[1]**3/6})
    assert H[1]
    mark=[a/b for a,b in zip(H,w)]
    P=[powers(X,j) for j in range(4)]
    Ah=[[Z]]
    def raw(i,j):
        return w[i]*(dot(Ah[i],powers(X,j))-X[i]**(j+1)/Q(j+1))
    def marked(i):
        return w[i]*dot(Ah[i],mark)
    def make(i,G=None,S=None):
        if i<=2:
            F=[p[:i+1] for p in P[:i+1]]
            out=[X[i]**(j+1)/Q(j+1) for j in range(i+1)]
            if i==2:
                out[-1]+=H[i]/w[i]
        elif i==3:
            F=[p[:4]for p in P]
            out=[X[i]**(j+1)/Q(j+1)for j in range(4)]
            out[2]+=H[i]/w[i]
            out[3]+=G[i]/w[i]
        else:
            F=[p[:5]for p in P]+[mark[:5]]
            out=[X[i]**(j+1)/Q(j+1)for j in range(4)]
            out[2]+=H[i]/w[i]
            out[3]+=G[i]/w[i]
            out.append(S[i]/w[i])
        Ah.append(pad(solve(F,out),i+1))

    make(1); make(2)
    G=complete(L,{0:Z,1:raw(1,3),2:raw(2,3),3:Z})
    make(3,G=G)
    S=complete(L,{0:Z,1:marked(1),2:marked(2),3:marked(3)})
    for i in range(4,8):
        make(i,G=G,S=S)
    i=7
    F0=P+[mark]
    tail=pad(solve([f[:5]for f in F0],[-f[i]for f in F0]),i)+[O]
    assert all(dot(tail,f)==0 for f in F0)
    cap=w[i]*u[i]*dot(tail,powers(X,4))
    assert cap
    alpha=-dot([raw(k,4)for k in range(8)],u)/cap
    Ah[-1]=[a+alpha*b for a,b in zip(Ah[-1],tail)]
    Djs=[[raw(i,j)for i in range(8)]for j in range(5)]
    assert Djs[0]==Djs[1]==[Z]*8 and Djs[2]==H and Djs[3]==G
    assert [marked(i)for i in range(8)]==S
    assert dot(Djs[4],u)==0
    assert all(dot(H,BP(j))==0 for j in range(4))
    assert dot(H,R)==dot(H,XR)==0
    assert all(dot(K,T)==0 for K in (G,S) for T in L)
    M=Matrix([[w[i]*a/w[j] for j,a in enumerate(pad(row,8))]for i,row in enumerate(Ah)])
    N=M.T
    assert M*vec(H)==vec(S)
    assert all(N[j,0] == 0 for j in range(8))
    k7=list(((eta-dd[6])*vec(k6)-EJ*dd+N*E*dd)/dd[7])
    oldblock=(EJ-N*E)*D + vec(k6)*D[6,:]+vec(k7)*D[7,:]
    newrows=[list(oldblock[i,:])+[N[i,j]for j in reversed(range(8))]
             for i in reversed(range(8))]
    rows=[pad(row,20)for row in A]+newrows
    b=wo+w[::-1]
    c20=c+ph[::-1]
    assert len(rows)==len(b)==len(c20)==20
    assert all(row[j]==0 for i,row in enumerate(rows) for j in range(i+1,20))
    assert all(sum(row)==ck for row,ck in zip(rows,c20))
    d20=d+[Z]*8
    for i,j in enumerate(reversed(range(8)),start=12):
        assert dot(rows[i],powers(c20,6))-c20[i]**7/7==k6[j]
        assert dot(rows[i],powers(c20,7))-c20[i]**8/8==k7[j]
        assert dot(rows[i],d20)==eta*k6[j]
    p6=[dot(row,powers(c20,6))-x**7/7 for row,x in zip(rows,c20)]
    p7=[dot(row,powers(c20,7))-x**8/8 for row,x in zip(rows,c20)]
    XX=[1-x for x in c20]
    assert all(dot(b,times(powers(XX,j),p6))==0 for j in range(7))
    assert all(dot(b,times(powers(XX,j),p7))==0 for j in range(5))
    print("Actual 20-row lower triangular fold, both printed vectors, three-axis H/S flag and six raw pairings.",flush=True)
    fail=dot(b,times(powers(c20,2),prior.act(rows,powers(c20,9))))-Q(1,130)
    assert Q(14500,10**12)<fail<Q(14501,10**12)
    print("Strict order-13 failure: original defect of c^2 A(c^9) in (14500,14501)/10^12.",flush=True)
    return locals()


def all_trees(T):
    # Exact rationals using the C-backed arithmetic for the original tree census.
    to=lambda x:fmpq(int(x.p),int(x.q))
    b=[to(x)for x in T["b"]]
    A=[[(j,to(x))for j,x in enumerate(row)if x]for row in T["rows"]]
    one,zero=fmpq(1),fmpq(0)
    @lru_cache(None)
    def mv(v):
        return tuple(sum((a*v[j]for j,a in row),zero)for row in A)
    @lru_cache(None)
    def stage(t):
        sub=[mv(stage(s))for s in t]
        return tuple(prod((u[i]for u in sub),start=one)for i in range(20))
    n=0
    for p in range(1,13):
        for t in prior.trees(p):
            assert sum((a*x for a,x in zip(b,stage(t))),zero)==fmpq(1,prior.den(t)),t
            n+=1
        print("ordinary degree",p,"cumulative",n,flush=True)
    assert n==7813
    print("All 7813 literal rooted conditions through order 12 are exactly satisfied.",flush=True)
    for p in (13,14):
        k=0
        for t in prior.trees(p):
            if all(prior.size(s)<=6 for s in t):
                sub=[mv(stage(s))for s in t]
                got=sum((b[i]*prod((u[i]for u in sub),start=one)for i in range(20)),zero)
                assert got==fmpq(1,prior.den(t)),t
                k+=1
        print(f"Degree {p}: exact literal replay of {k} trees with maximum root child size at most 6.",flush=True)


if __name__=="__main__":
    T=literal()
    if "--all-trees" in argv:
        all_trees(T)
