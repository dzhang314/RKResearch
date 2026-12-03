from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from functools import lru_cache
from hashlib import sha256
from math import prod

p=Path(__file__).resolve().parents[1]/"dirk14-thirteen-old-degree-eight-pure-inlet"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="53382c5c3dcbd5d0faa7ceae33929f09e9db22ec48cc700c09cd5ab83d412387"
out=StringIO()
with redirect_stdout(out):
    earlier=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,nz,check,Q=[earlier[k]for k in ("bb","Z","O","nz","check","Q")]
dot,solve,form,tr,det,ev=[earlier[k]for k in ("dot","solve","form","tr","det","ev")]
tree=earlier["tree"]
measured=[0,7,9,10,11]
delta=bb(Q(1,4096))

def append(base,tag):
    c,C=base["c"],base["C"]
    lam=base["l"]
    r=c[12]
    V=base["V"]
    selector=base["selector"]
    values=[r**(j+1)/(j+1)+(delta if j==5 else Z)for j in range(8)]
    sol=solve(V,values)
    tail=[dot(sol,L)for L in tr(selector)]
    A=base["A"][:12]+[tail]
    AA=[[lam*t for t in L]for L in A]
    assert len(tail)==13
    for i,L in enumerate(AA):
        assert len(L)==i+1
        check(sum(L,start=Z)-C[i])
    for j in range(8):
        check(dot(tail,[x**j for x in c])-values[j])
    assert bb("1.434")<tail[-1]<bb("1.435")
    @lru_cache(None)
    def phi(T):
        if not T:
            return [O]*13
        return [prod(P,start=O)for P in zip(*([dot(L,phi(V))for L in AA]for V in T),strict=True)]
    low,seven=[],[]
    count=0
    for n in range(1,9):
        for T in tree["trees"](n):
            vals=phi(T)
            old=base["phi"](T)
            for i in range(12):
                check(vals[i]-old[i])
            f=[v-bb(Q(n,tree["den"](T)))*x**(n-1)for v,x in zip(vals,C,strict=True)]
            if n<=6:
                check(f[12])
                low.append(f)
            if n<=7:
                for i in measured:check(f[i])
                seven.append(f)
            count+=1
    assert count==200
    r6,ib,_,_=form(low,k=4)
    assert r6==4
    F6b=[low[i]for i in ib[:4]]
    assert form(tr([[x**j for x in C]for j in range(9)]+F6b))[0]==13
    for L in selector:
        for f in base["F6b"]:
            check(dot(L,f))
    rho5=[dot(L,[x**5 for x in C])-C[i]**6/6 for i,L in enumerate(AA)]
    check(rho5[12]-lam**6*delta)
    assert rho5[12]>bb("0.00001")
    assert all(abs(C[i]-C[j]).lower()>bb(".018")for k,i in enumerate(measured+[12])for j in (measured+[12])[k+1:])
    hh=[dot(L,[x*x for x in C])-C[i]**3/3 for i,L in enumerate(AA)]
    d=[x**3*y for x,y in zip(C,hh,strict=True)]
    for a,b in zip(d,base["dv"],strict=True):
        check(a-b)
    B7=tr(F6b+[d,rho5])
    rr,K,_,_=form(B7,k=6)
    assert rr==6
    for v in seven:
        a=solve([B7[i]for i in K[:6]],[v[i]for i in K[:6]])
        for L,x in zip(B7,v,strict=True):
            check(dot(L,a)-x)
    dec=base["dec"]
    Dp=[dec([C[i]**j*d[i]for i in range(13)])for j in range(3)]
    for U,V in zip(Dp,base["Dp"],strict=True):
        for a,b in zip(U,V,strict=True):
            check(a-b)
    P5=dec(rho5)
    for P in Dp+[P5]:
        for i in measured:
            check(ev(P,C[i]))
    for P in Dp:
        check(ev(P,C[12]))
    check(ev(P5,C[12])-rho5[12])
    pivot=det([P[5:]for P in Dp+[P5]])
    if tag==1:assert bb("3.4008e-11")<pivot<bb("3.4009e-11")
    else:assert bb("6.9278e-10")<pivot<bb("6.9279e-10")
    assert form([P[5:]for P in Dp+[P5]])[0]==4
    print(f"Seed {tag}: actual first 12 untouched, 200 rooted comparisons, pure-through-six dirty thirteenth; F6/F7 4/6 and BP3 four-column decode.")
    return dict(locals())

BANKS=[append(base,i)for i,base in enumerate(earlier["BANKS"],1)]
