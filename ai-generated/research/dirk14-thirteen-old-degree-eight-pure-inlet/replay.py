from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from functools import lru_cache
from hashlib import sha256
from math import prod

p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-zero-whole-pool-radical-five"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="e601b0e6ee790f00e208f1d02ecc12cf0b8420cba357a1ee59698082fcffec14"
buf=StringIO()
with redirect_stdout(buf):
    previous=run_path(str(p))
assert buf.getvalue()==p.with_name("expected.txt").read_text()
BBS=previous["BBS"]
raw=previous["d"]
bb,Z,O,nz,check,Q=[previous[k]for k in ("bb","Z","O","nz","check","Q")]
dot,solve,form,tr,det,ev=[raw[k]for k in ("dot","solve","form","tr","det","ev")]
tree=raw["tree"]
r0=bb(Q(1,2))
# This is an unscaled physical clock, not an auxiliary scalar coefficient.
E=lambda i:[O if j==i else Z for j in range(13)]
measure=[0,7,9,10,11,12]
def append(D,tag):
    c=D["CA"]+[r0]
    assert all(abs(c[i]-c[j]).lower()>bb(".03")for k,i in enumerate(measure)for j in measure[k+1:])
    selector=[E(0),E(7),D["bb8"]+[Z]*5,D["nu"]+[Z]*4,
              E(9),E(10),E(11),E(12)]
    V=[[dot(L,[x**j for x in c]) for L in selector]for j in range(8)]
    assert bb("-4.42e-8")<det(V)<bb("-4.41e-8")
    sol=solve(V,[r0**(j+1)/(j+1)for j in range(8)])
    a13=[dot(sol,L)for L in tr(selector)]
    assert bb("1.034")<a13[12]<bb("1.035")
    A=D["A"]+[a13]
    l=previous["lam"]
    for i,L in enumerate(A):
        assert len(L)==i+1
        check(sum(L,start=Z)-c[i])
    for j in range(8):check(dot(a13,[p**j for p in c])-r0**(j+1)/(j+1))
    C=[l*x for x in c]
    AA=[[l*x for x in L]for L in A]
    @lru_cache(None)
    def phi(T):
        if not T:return [O]*13
        return [prod(X,start=O)for X in zip(*([dot(L,phi(V))for L in AA]for V in T),strict=True)]
    F6,F7,F8,F9=[],[],[],[]
    cnt=0
    for n in range(1,10):
        for T in tree["trees"](n):
            rr=[v-bb(Q(n,tree["den"](T)))*x**(n-1)
                for v,x in zip(phi(T),C,strict=True)]
            if n<=8:
                check(rr[12])
            if n<=7:
                for i in measure:check(rr[i])
            for F,N in ((F6,6),(F7,7),(F8,8),(F9,9)):
                if n<=N:F.append(rr)
            cnt+=1
    assert cnt==486
    T=(((),(),(),(),((),())),)
    assert tree["den"](T)==216
    fail=phi(T)[12]-C[12]**8/24
    assert bb("-2.2e-7")<fail<bb("-7.7e-8")
    rk,ids,_,_=form(F6,k=4)
    assert rk==4
    F6b=[F6[i]for i in ids[:4]]
    for L in selector:
        for f in F6b:check(dot(L,f))
    MM=tr([[x**j for x in C]for j in range(9)]+F6b)
    assert form(MM)[0]==13
    dec=lambda v:solve(MM,v)[:9]
    hh=[dot(L,[x*x for x in C])-x**3/3 for L,x in zip(AA,C,strict=True)]
    dv=[x**3*y for x,y in zip(C,hh,strict=True)]
    ex=dot(AA[12],dv)
    check(ex)
    check(dot(AA[12],[x**6 for x in C])-C[12]**7/7)
    check(dot(AA[12],[x**7 for x in C])-C[12]**8/8)
    Dp=[dec([x**j*v for x,v in zip(C,dv,strict=True)])for j in range(3)]
    assert form([P[6:]for P in Dp])[0]==3
    assert bb(".06")<Dp[0][8]<bb(".19")
    for P in Dp:
        for i in measure:check(ev(P,C[i]))
    rh=[dot(L,[x**6 for x in C])-x**7/7 for L,x in zip(AA,C,strict=True)]
    W=F6b+[[x**j*v for x,v in zip(C,dv,strict=True)]for j in range(2)]+[rh]
    WWW=tr(W)
    r,is0,M0,p0=form(WWW,k=7)
    assert r==7
    sq=[WWW[i]for i in is0[:7]]
    for f in F8:
        alpha=solve(sq,[f[i]for i in is0[:7]])
        for L,x in zip(WWW,f,strict=True):check(dot(L,alpha)-x)
    print(f"Seed {tag}: 13 old, strict 8-detector rank and degree-eight decoder, 200 true size≤8 profiles and a live size-nine deviation.")
    return dict(locals())
BANKS=[append(D,i)for i,D in enumerate(BBS,1)]
