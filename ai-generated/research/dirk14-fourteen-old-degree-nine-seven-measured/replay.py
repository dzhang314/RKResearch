from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-thirteen-old-degree-eight-pure-inlet"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="53382c5c3dcbd5d0faa7ceae33929f09e9db22ec48cc700c09cd5ab83d412387"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="f1253bd8207c6a6b7ff6629dceabab860a2eb7f46e152839743034cf8b3428a0"
out=StringIO()
with redirect_stdout(out):
    a=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,Q,nz,check,dot,solve,tr,form,ev,tree=[a[k]for k in (
    "bb","Z","O","Q","nz","check","dot","solve","tr","form","ev","tree",
)]
lam=a["previous"]["lam"]
measured=a["measure"]+[13]
t=bb(Q(4,5))

def det(A):
    A=[L.copy()for L in A]
    d=O
    for j in range(len(A)):
        R=[i for i in range(j,len(A))if 0 not in A[i][j]]
        assert R
        k=max(R,key=lambda i:abs(A[i][j]).lower())
        if k!=j:
            A[j],A[k]=A[k],A[j]
            d=-d
        m=A[j][j]
        d*=m
        for L in A[j+1:]:
            f=L[j]/m
            for k in range(j+1,len(A)):
                L[k]-=f*A[j][k]
    return d

def append(B):
    c=B["c"]+[t]
    C=[lam*x for x in c]
    X=[O-C[i]for i in measured]
    assert X[0]==O and all(Z<x<O for x in X[1:])
    assert bb(".5162")<X[-1]<bb(".5164")
    assert all(abs(x-y).lower()>bb(".025")for x,y in combinations(X,2))
    S=[L+[Z]for L in B["selector"]]+[[Z]*13+[O]]
    V=[[dot(L,[x**j for x in c])for L in S]for j in range(9)]
    assert bb("7.99e-11")<det(V)<bb("8.01e-11")
    tap=solve(V,[t**(j+1)/(j+1)for j in range(9)])
    last=[lam*dot(tap,L)for L in tr(S)]
    A=B["AA"]+[last]
    assert bb("-.0610")<last[-1]<bb("-.0607")
    for i,L in enumerate(A):
        assert len(L)==i+1
        check(sum(L,start=Z)-C[i])
    for j in range(9):
        check(dot(last,[x**j for x in C])-C[-1]**(j+1)/(j+1))
    F6b=[F+[Z]for F in B["F6b"]]
    d=B["dv"]+[Z]
    checks=[0,0,0]
    F=[[]for _ in range(10)]
    @lru_cache(None)
    def phi(T):
        if not T:
            return [O]*14
        return [prod(X,start=O)for X in zip(*([dot(L,phi(U))for L in A]for U in T),strict=True)]
    for n in range(1,10):
        for T in tree["trees"](n):
            v=[y-bb(Q(n,tree["den"](T)))*x**(n-1) for x,y in zip(C,phi(T),strict=True)]
            for j in range(n,10):
                F[j].append(v)
            if n<=7:
                for i in measured:
                    check(v[i])
                    checks[1]+=1
            if n<=8:
                for i in (12,13):
                    check(v[i])
                    checks[2]+=1
            checks[0]+=1
    assert checks==[486,595,400]
    assert [form(F[j])[0]for j in (6,7,8)]==[4,5,7]
    for L in S:
        for f in F6b+[d]:
            check(dot(L,f))
    d6=[dot(L,[x**6 for x in C])-C[i]**7/7 for i,L in enumerate(A)]
    T=((tuple(()for i in range(6)),),)
    assert tree["den"](T)==504
    fail=phi(T)[13]-C[13]**8/56
    check(fail-dot(last,d6))
    assert bb("1.60e-6")<fail<bb("1.65e-6")
    assert bb("-2.9e-7")<dot(last,[x*y for x,y in zip(C,d,strict=True)])<bb("-1.0e-7")
    K=tr([[x**j for x in C]for j in range(10)]+F6b)
    assert form(K)[0]==14 and bb("2.2e-34")<det(K)<bb("8.1e-33")
    def decoder(v):
        return solve(K,v)[:10]
    marks=[decoder([x**j*y for x,y in zip(C,d,strict=True)])for j in range(3)]
    assert bb("-3.5e-6")<det([P[7:]for P in marks])<bb("-1.6e-7")
    for P in marks:
        for i in measured:
            check(ev(P,C[i]))
    assert bb("1.24")<marks[0][9]<bb("3.31")
    print(f"Embedding {B['tag']}: 14 causal old rows, ranks 4/5/7 and 14-column decoder; 595+400 measured/appended profiles and strict size-nine failure.")
    print(f"Embedding {B['tag']}: three true grade-seven/eight/nine marks span B7 P2; original degree-nine coefficient live.")
    return dict(locals())

BANKS=[append(B)for B in a["BANKS"]]
