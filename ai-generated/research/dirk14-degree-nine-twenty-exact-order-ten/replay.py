from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from math import prod
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-degree-nine-six-new-raw-and-restores"/"replay.py"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="080b789e6be5f6c9e3bfb8380c945fad927ab07745c16e49258c0f9968c071c4"
assert sha256(p.read_bytes()).hexdigest()=="4cf1e6b98df90d538d6cf6bd8092e5cf5ea83da81803f6bffffc12259752574b"
out=StringIO()
with redirect_stdout(out):
    r=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,check,dot,itg,mul,hull,iold=[r[k]for k in ("bb","Z","O","check","dot","itg","mul","hull","iold")]
tree=r["old"]["tree"]

def ev(P,x):
    v=Z
    for c in reversed(P):
        v=v*x+c
    return v

def assemble(E):
    y=E["Y"]
    cnew=[O-x for x in reversed(y)]
    C=E["oldB"]["C"]+cnew
    A=[L.copy()for L in E["oldB"]["A"]]
    N=[[E["M"][5-j][5-i]for j in range(i+1)]for i in range(6)]
    k=E["K"]
    D=E["oldB"]["decoder"]
    P=[D([O if j==i else Z for j in range(14)])for i in range(14)]
    for i,x in enumerate(cnew):
        A.append([ev([Z]+[p/(j+1)for j,p in enumerate(q)],x)
                  -sum((t*ev(q,z)for t,z in zip(N[i],cnew[:i+1],strict=True)),start=Z)
                  +sum((k[j-6][5-i]*q[j]for j in range(6,10)),start=Z)
                  for q in P]+N[i])
    for i,L in enumerate(A):
        assert len(L)==i+1 and all(abs(q).upper()<100 for q in L)
        check(sum(L,start=Z)-C[i])
    W=[Z]*14+E["w"][::-1]
    for i,w in zip(iold,E["W"][:7],strict=True):
        W[i]=w
    assert len(W)==len(C)==len(A)==20 and sum(0 not in v for v in W)==13
    R=E["R"]
    J=[itg(mul(R,hull(y[:i]+y[i+1:])))for i in range(6)]
    Pg=[prod(x-z for j,z in enumerate(y)if j!=i)for i,x in enumerate(y)]
    raw=-E["alpha"]*sum((x*j/(n*p)for x,j,n,p in zip(y,J,E["num"][7:],Pg,strict=True)),start=Z)
    r6=[dot(L,[x**6 for x in C])-C[i]**7/7 for i,L in enumerate(A)]
    P6=D(r6[:14])
    Gamma6=[r6[14+5-i]-ev(P6,O-x)for i,x in enumerate(y)]
    gate=dot(E["D"][2],Gamma6)
    check(gate-raw)
    @lru_cache(None)
    def phi(T):
        if not T:
            return [O]*20
        return [prod(P,start=O)for P in zip(*([dot(L,phi(U))for L in A]for U in T),strict=True)]
    count=0
    for n in range(1,11):
        for T in tree["trees"](n):
            check(dot(W,phi(T))-O/tree["den"](T))
            count+=1
    assert count==1205
    T=((),(),(tuple(()for _ in range(6)),))
    assert T in tree["trees"](11) and tree["den"](T)==616
    fail=dot(W,phi(T))-O/616
    assert bb("-5.18e-7")<fail<bb("-5.15e-7")
    check(fail-gate)
    print(f"Embedding {E['oldB']['B']['tag']}: 20 lower triangular rows, 13 live weights, all 1205 literal through-ten conditions and strict tree-616 failure at eleven.")
    return dict(locals())

TABLEAUS=[assemble(E)for E in r["BANKS"]]
