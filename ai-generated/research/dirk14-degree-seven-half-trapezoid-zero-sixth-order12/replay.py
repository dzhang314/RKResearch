#!/usr/bin/env python3
"""Literal 20-stage construction with the altered half-trapezoid bank."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
from sympy import Rational as Q

root = Path(__file__).resolve().parents[1]
base = root / "dirk14-degree-seven-half-trapezoid-zero-sixth-print"
assert sha256((base / "SHA256SUMS").read_bytes()).hexdigest() == (
    "d924821b8c05e6c3d8d811df5370862ede8efedb118c6de0487909038f70eb72"
)
spec = spec_from_file_location("zero_print_old", base / "replay.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)


class Calc:
    def __init__(self,state):
        self.Z,self.O,self.co,self.fld=(state[k]for k in ("Z","O","cv","fld"))

    def dot(self,a,b):
        return old.dot(a,b,self.Z)

    def transpose(self,A):
        return [list(row)for row in zip(*A)]

    def vec(self,A,x):
        return [self.dot(u,x)for u in A]

    def append_root(self,p,x):
        out=[self.Z]*(len(p)+1)
        for j,v in enumerate(p):
            out[j]-=x*v
            out[j+1]+=v
        return out

    def hull(self,xs):
        p=[self.O]
        for x in xs:
            p=self.append_root(p,x)
        return p

    def ev(self,p,x):
        a=self.Z
        for y in p[::-1]:
            a=a*x+y
        return a

    def J(self,p):
        return [self.Z]+[a/self.co(j+1)for j,a in enumerate(p)]

    def solve(self,C,b,n=None,full=False):
        if n is None:
            n=len(C[0])
        out,piv=old.gauss([list(r)+[s]for r,s in zip(C,b)],self.O,self.Z)
        if n in piv:
            return None,piv
        if full:
            assert len(piv)==n,(len(piv),n)
        x=[self.Z]*n
        for i,j in enumerate(piv):
            x[j]=out[i][-1]
        assert self.vec(C,x)==list(b)
        return x,piv


def fixture():
    state=old.fixture()
    K=Calc(state)
    Z,O,c=K.Z,K.O,K.co
    oc,oh,og,Ao,pure=(state[k]for k in ("c","h","g","rows","pure"))
    ox=[O-oc[i]for i in pure]
    fixed=[c(Q(i,7))for i in range(1,7)]
    # One exact geometric control buys scalar degree 12, including the highest
    # decoder integration-by-parts degree needed by order 12.
    V=K.hull(ox+fixed)
    den=K.ev(K.J(V),O)
    assert den
    new_label=K.ev(K.J([Z]+V),O)/den
    sites=ox+fixed+[new_label]
    assert len(set(sites))==12
    assert new_label and new_label not in ox
    print("Guarded exact degree-12 scalar rule, twelve numerical labels, thirteen live physical weights.",flush=True)
    weights=[]
    for i,x in enumerate(sites):
        p=K.hull(sites[:i]+sites[i+1:])
        w=K.ev(K.J(p),O)/K.ev(p,x)
        assert w
        weights.append(w)
    assert all(K.dot(weights,[x**j for x in sites])==O/c(j+1)for j in range(13))
    bo=[Z]*12
    for i,w in zip(pure,weights[:5]):
        bo[i]=w
    assert pure[1]==7 and ox[1]==Z
    bo[7]/=c(2)
    X=[Z]+fixed+[new_label]              # actual reverse new chronology
    w=[bo[7]]+weights[5:]
    assert len(X)==len(w)==8 and all(w)
    bvals=[K.ev(K.hull(ox),x)for x in X]
    assert not bvals[0] and all(bvals[1:])
    pad=lambda v,j:[u*x**j for u,x in zip(v,X)]
    powX=lambda j:[x**j for x in X]
    mult=lambda a,b:[x*y for x,y in zip(a,b)]

    # Arbitrary-input old decoder and the true single marked size-eight birth.
    owner=K.transpose(state["features"](7))
    dec=lambda v:K.solve(owner,v,full=True)[0][:8]
    d=[x**3*h for x,h in zip(oc,oh)]
    dp=dec(d)
    u=[K.ev(dp,O-x)for x in X]
    assert dp[7] and all(u[1:]) and not u[0]
    ap=dec(K.vec(Ao,d))
    T=[K.ev(K.J(dp),O-x)-K.ev(ap,O-x)for x in X]
    pp=dec(K.vec(Ao,[x**7 for x in oc]))
    k7old=[K.ev(pp,O-x)-(O-x)**8/c(8)for x in X]
    rho7=[a-x**8/c(8)for a,x in zip(K.vec(Ao,[x**7 for x in oc]),oc)]
    k_mom=[-K.dot(bo,[a*(O-x)**j for a,x in zip(rho7,oc)])for j in range(5)]

    # r = D2/w: fixed first two actual rows, satisfy true BP3 pairing.
    def complete(prefix,indices,degrees):
        v=[Z]*8
        for i,x in prefix.items():
            v[i]=x
        C=[[w[i]*bvals[i]*X[i]**j for i in indices]for j in range(degrees)]
        b=[-K.dot(v,mult(w,pad(bvals,j)))for j in range(degrees)]
        q,_=K.solve(C,b,full=True)
        for i,z in zip(indices,q):
            v[i]=z
        assert all(not K.dot(mult(v,w),pad(bvals,j))for j in range(degrees))
        return v

    deviations2=complete({1:X[1]**3/c(6),2:Z,3:Z},list(range(4,8)),4)
    D2=mult(w,deviations2)
    assert D2[1] and not D2[0]
    low={i:None for i in range(8)}
    low[0]=[Z]*8
    low[1]=[X[1]/c(2)]*2+[Z]*6
    for i in (2,):
        bx=[X[i],X[i]**2/c(2),X[i]**3/c(3)+deviations2[i]]
        q,_=K.solve([powX(j)[:i+1]for j in range(3)],bx,full=True)
        low[i]=q+[Z]*(7-i)
    third0={1:X[1]**4/c(4),2:K.dot(low[2],powX(3))-X[2]**4/c(4),3:Z,4:Z}
    deviations3=complete(third0,list(range(5,8)),3)
    D3=mult(w,deviations3)
    i=3
    q,_=K.solve([powX(j)[:i+1]for j in range(4)],
                [X[i],X[i]**2/c(2),X[i]**3/c(3)+deviations2[i],X[i]**4/c(4)+deviations3[i]],full=True)
    low[i]=q+[Z]*(7-i)
    Sdiv=complete({i:K.dot(low[i],deviations2)for i in range(4)},list(range(5,8)),3)
    S=mult(w,Sdiv)
    # Last four reverse rows pay P3 and the real D2/w input.
    tests=[powX(j)for j in range(4)]+[deviations2]
    C=[r[:5]for r in tests]
    delta=[]
    for i in range(4,8):
        bx=[X[i],X[i]**2/c(2),X[i]**3/c(3)+deviations2[i],X[i]**4/c(4)+deviations3[i],Sdiv[i]]
        q,_=K.solve(C,bx,full=True)
        low[i]=q+[Z]*3
        for l in range(5,i+1):
            q,_=K.solve(C,[-v[l]for v in tests],full=True)
            row=q+[Z]*3
            row[l]=O
            assert K.vec(tests,row)==[Z]*5
            delta.append((i,row))
    assert len(delta)==6
    H=[low[i]for i in range(8)]
    def raw_N(H):
        return [[w[j]*H[j][i]/w[i]for j in range(8)]for i in range(8)]
    def d_j(H,j):
        return [w[i]*(a-X[i]**(j+1)/c(j+1))for i,a in enumerate(K.vec(H,powX(j)))]
    U0=[a-b for a,b in zip(T,K.vec(raw_N(H),u))]
    ndelta=[[-w[i]*u[i]*row[j]/w[j]for j in range(8)]for i,row in delta]
    features,targets=[],[]
    for j,b in enumerate(k_mom):
        features.append([Z]*6+pad(w,j))
        targets.append(b)
    for v in (D2,pad(D2,1),S,D3):
        features.append([K.dot(v,a)for a in ndelta]+[dp[7]*a for a in v])
        targets.append(-K.dot(v,U0))
    features.append([Z]*6+D2)
    targets.append(K.dot(D2,k7old))
    features.append([w[i]*u[i]*K.dot(row,powX(4))for i,row in delta]+[Z]*8)
    targets.append(-K.dot(d_j(H,4),u))
    coeff,piv=K.solve(features,targets)
    print("Actual combined late affine matrix coefficient/augmented rank:",len(piv)-int(14 in piv),len(piv),flush=True)
    assert coeff is not None and len(piv)==9
    for (i,R),x in zip(delta,coeff[:6]):
        H[i]=[a+x*b for a,b in zip(H[i],R)]
    k7=coeff[6:]
    N=raw_N(H)
    U=[a-b+dp[7]*ki for a,b,ki in zip(T,K.vec(N,u),k7)]
    G=[a-b for a,b in zip(k7,k7old)]
    def vanishes(v,axes):
        assert all(not K.dot(v,a)for a in axes)
    assert d_j(H,0)==d_j(H,1)==[Z]*8
    assert d_j(H,2)==D2 and d_j(H,3)==D3
    assert K.vec(K.transpose(N),D2)==S
    assert K.vec([pad(w,j)for j in range(5)],k7)==k_mom
    BP2=[pad(bvals,j)for j in range(3)]
    BP3=BP2+[pad(bvals,3)]
    vanishes(D2,BP3+[U,pad(U,1),G]+[K.vec(N,a)for a in BP2+[U]])
    vanishes(D3,BP2+[U])
    vanishes(d_j(H,4),[u])
    print("Actual D2 kills the full size-nine span, D3 the size-eight span, D4 the size-seven direction.",flush=True)

    return locals()


def literal(state):
    K,Z,O,c=(state[k]for k in ("K","Z","O","c"))
    X,w,bo,N,k7,Ao,oc,dec=(state[k]for k in ("X","w","bo","N","k7","Ao","oc","dec"))
    cols=[dec([O if i==j else Z for i in range(12)])for j in range(12)]
    Ec=[[K.ev(p,O-x)for p in cols]for x in X]
    printJ=[[K.ev(K.J(p),O-x)for p in cols]for x in X]
    cross=[[a-b+k7[i]*p[7]for a,b,p in zip(printJ[i],K.vec(K.transpose(Ec),N[i]),cols)]
           for i in range(8)]
    A=[row+[Z]*(20-len(row))for row in Ao]
    for i in range(7,-1,-1):
        q=cross[i]+N[i][::-1]
        A.append(q)
    cc=oc+[O-x for x in X[::-1]]
    b=bo+w[::-1]
    assert len(A)==len(cc)==len(b)==20
    assert all(not A[i][j]for i in range(20)for j in range(i+1,20))
    assert K.vec(A,[O]*20)==cc
    assert K.vec(A,cc)==[x*x/c(2)for x in cc]
    assert len(set(x for x,bv in zip(cc,b) if bv))==12 and sum(x==O for x in cc)==2
    assert cc[7]==cc[-1]==O and b[7]==b[-1] and b[7] and A[7]!=A[-1]
    assert sum(map(bool,b))==13
    for j in range(13):
        assert K.dot(b,[x**j for x in cc])==O/c(j+1)
    print("Literal twenty lower-triangular rows, true clocks and two separate live endpoint copies.",flush=True)

    evalA=lambda v:K.vec(A,v)
    # Original tree of size 13: one size-seven child c^3*A(c^2)
    # with five leaf siblings, not an abstract failed surrogate.
    a2=evalA([x*x for x in cc])
    tau=[x**3*v for x,v in zip(cc,a2)]
    stage=[x**5*v for x,v in zip(cc,evalA(tau))]
    defect=K.dot(b,stage)-O/c(273)
    assert defect
    print("Strict exact order-13 failure on c^5 * A(c^3 * A(c^2)).",flush=True)
    return locals()


def literal_rooted(state,s,all_trees):
    K,Z,O,c=(state[k]for k in ("K","Z","O","c"))
    A,cc,b,Ec=(s[k]for k in ("A","cc","b","Ec"))
    D2,D3,H=(state[k]for k in ("D2","D3","H"))
    D4=state["d_j"](H,4)
    s0=old.prior

    @lru_cache(None)
    def phi(T):
        # Normalize by the scalar profile of the children, so a pure
        # size-n output always has profile c^(n-1), without division.
        if not T:
            return tuple([O]*20)
        return tuple(prod(v,start=O)for v in zip(*(into(C)for C in T)))

    @lru_cache(None)
    def into(T):
        q=c(s0.size(T))
        return tuple(q*x for x in K.vec(A,phi(T)))

    for m in range(1,10):
        tests=[v for j,v in ((9,D2),(8,D3),(7,D4)) if m<=j]
        for T in s0.trees(m):
            v=phi(T)
            R=[a-e for a,e in zip(v[12:][::-1],K.vec(Ec,v[:12]))]
            if m<=6:
                assert all(not x for x in R)
            for D in tests:
                assert not K.dot(D,R),(m,T)
            assert K.dot(b,v)==O/c(m),(m,T)
    print("All 486 literal original profiles through nine independently checked against the paid covectors.",flush=True)
    if all_trees:
        total=486
        for m in range(10,13):
            for T in s0.trees(m):
                assert K.dot(b,phi(T))==O/c(m),(m,T)
            total+=len(s0.trees(m))
            print(f"Literal original rooted readouts through {m}: {total}.",flush=True)
        assert total==7813


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--all-trees",action="store_true")
    args=p.parse_args()
    f=fixture()
    literal_rooted(f,literal(f),args.all_trees)
