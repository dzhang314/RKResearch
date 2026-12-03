#!/usr/bin/env python3
"""Three earlier placements on a single vanished nonlast pure-pair coefficient."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
n,d=next((n,d) for n,d in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
parent=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
            sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
src=parent/'gate.py'
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(t,For) for t in tree.body[:-1])
L=ModuleType('past_moments'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)

def eval_two(K,R,b,c,z,which,slot):
    one,zero=K(1),K(0)
    def s(v):
        if isinstance(v,P):return v
        return P({(0,0):v if isinstance(v,type(zero)) else K(v)})
    class P:
        def __init__(t,m):t.a={k:v for k,v in m.items() if v!=zero}
        def __add__(t,v):
            a=t.a.copy()
            for k,w in s(v).a.items():a[k]=a.get(k,zero)+w
            return P(a)
        __radd__=__add__
        def __neg__(t):return P({k:-v for k,v in t.a.items()})
        def __sub__(t,v):return t+-s(v)
        def __rsub__(t,v):return s(v)+-t
        def __mul__(t,u):
            a={}
            for (i,j),v in t.a.items():
                for (k,l),w in s(u).a.items():
                    p=(i+k,j+l);a[p]=a.get(p,zero)+v*w
            return P(a)
        __rmul__=__mul__
        def __truediv__(t,v):return t*(one/v)
        def get(t,j,n=3):return R([t.a.get((i,j),zero) for i in range(n+1)])
    U=P({(1,0):one});V=P({(0,1):one})
    a=one; ts=(a,b,c); A=[]
    for i,t in enumerate(ts):
        u,v=tuple(q for j,q in enumerate(ts) if i!=j)
        A.append((-3*z*z+5*(u+v)*z-10*u*v)/(t*(t-u)*(t-v)))
    assert A[which]==zero and all(v!=zero for i,v in enumerate(A) if i!=which)
    P0,Q0,T,S=((z,a,b,c),(a,z,b,c),(a,b,z,c))[slot]
    t=(P0,Q0,T);e=P0**3/6
    Da,Db=((U,V),(s(e),V),(s(e),U))[slot]
    W=-(Da*A[0]+Db*A[1])/A[2]
    M3,M4=L.basis(K,t,True),L.basis(K,t+(S,),True)
    J2,J3=L.basis(K,t[:2],False),L.basis(K,t,False)
    def at(a,t):
        q=s(zero)
        for d in reversed(a):q=q*t+d
        return q
    T0=(s(Q0**3/6)-U)/(P0*(Q0-P0));de=s(Q0/2)-T0*(P0/Q0)
    HH=L.interp(J2,(U*(P0/2),U*de+T0*e))
    LL=L.interp(J2,(U*(3*P0/2),U*(P0+Q0)+Q0**3*(Q0-2*P0)/12))
    Y=L.taps(M3,(U*(T*T/2),U*(s(T**3/3)+V),U*(T**4/4)+V*at(LL,T)))
    D=(s(e),U,V)
    F=sum(w*d for w,d in zip(Y,D))-V*at(HH,T)
    K1=L.interp(J3,(U*V*(P0**2/2),V*(U*de*Q0+T0*e*P0),
                         sum(w*d*t0 for t0,w,d in zip(t,Y,D))))
    L5=L.interp(J3,(U*V*(9*P0**2/5),V*(T0*(P0**4)+de*(Q0**4)-Q0**5/5),
                         sum(w*(t0**4) for t0,w in zip(t,Y))-U*(T**5/5)))
    X=L.taps(M4,(U*V*(S*S/2),U*V*(s(S**3/3)+W),U*V*(S**4/4)+W*V*at(LL,S),
                  U*V*(S**5/5)+W*at(L5,S)))
    G=sum(w*d for w,d in zip(X,D+(W,)))-W*V*at(HH,S)
    J=sum(w*d*(t0-S) for t0,w,d in zip(t,X,D))-W*(at(K1,S)-V*S*at(HH,S))
    # W is a pure nonzero multiple of U, V or a nonzero constant.
    typ=(1 if slot<2 else 0) if which==0 else (0 if slot==0 else None)
    def div(g):
        if typ is None:return g
        assert all(k[typ]>=1 for k in g.a)
        return P({tuple(j-int(i==typ) for i,j in enumerate(k)):d for k,d in g.a.items()})
    G,J=div(G),div(J)
    def allowed(g):
        A=({1,2},{0,1,2},{0,1})
        return all(j<3 and i in A[j] for i,j in g.a)
    assert all(allowed(g) for g in (F,G,J))
    return F,G,J,A

def down(K,R,F,G,m,n):
    z=R(0)
    h=tuple(F.get(j) for j in range(m,-1,-1));g=tuple(G.get(j) for j in range(n,-1,-1))
    rs=[(z,)*i+h+(z,)*(n-1-i) for i in range(n)]+[(z,)*i+g+(z,)*(m-1-i) for i in range(m)]
    return L.detring(R,rs)


for p in (202751,202987):
    ns=L.prime_nodes(p)
    from itertools import combinations
    cached={(a,b):L.factors(p,(10*a*b%p,-5*(a+b)%p,3)) for a,b in combinations(ns,2)}
    norms=[[[1]*6 for _ in range(3)] for _ in range(2)]
    counts=[[0]*3 for _ in range(2)]
    for a,b,c in permutations(ns,3):
        b0,c0=b*pow(a,-1,p)%p,c*pow(a,-1,p)%p
        for which,(u,v) in enumerate(((b,c),(a,c))):
            for f in cached[tuple(sorted((u,v)))]:
                K,R,z,norm,d=L.field(p,f)
                z=z/K(a); zero=K(0)
                diff=z*(z-1)*(z-K(b0))*(z-K(c0))
                assert diff!=zero
                for slot in range(3):
                    F,G,J,Piv=eval_two(K,R,K(b0),K(c0),z,which,slot)
                    H=down(K,R,F,G,2,2); K0=down(K,R,F,J,2,2)
                    assert H[0]==K0[0]==zero and H.degree()==K0.degree()==7
                    A,B=(R([T[i] for i in range(1,8)]) for T in (H,K0))
                    dt=L.padded(K,A,B,6,6)
                    piv=prod(x for i,x in enumerate(Piv) if i!=which)
                    assert all(v!=zero for v in (diff,piv,H[7],K0[7],dt))
                    vals=(diff,piv,H[7],K0[7],dt,K(a))
                    norms[which][slot]=[a*norm(v)%p for a,v in zip(norms[which][slot],vals)]
                    assert all(norms[which][slot])
                    counts[which][slot]+=d
    for which in range(2):
        for slot in range(3):
            assert counts[which][slot]==240
            print(p,which,slot,counts[which][slot],
                  "complete clock degrees; clock, pivot, rate leaders and true padded norm:",*norms[which][slot],flush=True)

