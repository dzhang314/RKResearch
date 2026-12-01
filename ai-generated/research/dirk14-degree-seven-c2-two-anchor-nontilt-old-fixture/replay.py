#!/usr/bin/env python3
"""Complete the exact non-tilted old bank from its two-contact rectangle."""
from box import *
from identities import verify
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import importlib.util

def detA(M):
    n=len(M); a=A(0)
    for s in permutations(range(n)):
        v=A(1)
        for i,j in enumerate(s):v*=M[i][j]
        a+=(-v if sum(s[i]>s[j] for i in range(n)for j in range(i+1,n))%2 else v)
    return a
def sign(x):
    return 1 if x>0 else -1 if x<0 else 0
def ball(lo,hi):
    return arb(A((lo+hi)/2),A((hi-lo)/2))
def solve(M,b=None):
    n=len(M)
    U=[row[:]+([v]if b is not None else [])for row,v in zip(M,b if b is not None else [0]*n)]
    for k in range(n):
        js=[j for j in range(k,n)if live(U[j][k])]; assert js
        j=js[0]; U[j],U[k]=U[k],U[j]
        P=U[k][k]; U[k]=[c/P for c in U[k]]
        for i in range(k+1,n):
            u=U[i][k]
            U[i]=[a-u*b for a,b in zip(U[i],U[k])]
    if b is None:return
    sol=[A(0)]*n
    for j in range(n-1,-1,-1):
        sol[j]=U[j][-1]-dot(U[j][j+1:n],sol[j+1:])
    return sol

def rootbase():
    cs=[A(x).mid()for x in ["0.788020134587195248927191240416825493010969063791083116881295",
        "0.618090523729702872287374912871991737433227941337077901305846"]]
    XY,D=contraction(cs,A("1e-34"))
    p,y=XY
    d,m,lam,sig,mu=[D[x]for x in ["d","m","lam","sig","mu"]]
    assert live(lam)
    assert A("0.969")<d<A("0.972")
    # Bordered last-pure correction equation, exact and continuous on guards.
    c4=A(C.nth(4)); p2=pf(t*t)*C
    target6=lambda x:lam*ev(L,x)
    target7=lambda x:A(eta)*ev(L7,x)+sig*ev(L,x)
    def column(u,delta):
        c,b=ev(C,u),(u-1)*delta
        return [c,b,u*((1-mu)*c+b),u*c,u*u*c]
    fixed=[column(d,m-ev(P,d)),column(p,-ev(P,p)),column(y,-ev(P,y))]
    def contact(x):
        v=target6(x); a=target7(x)
        rhs=[ev(J,x),ev(E-T,x),(1-mu)*ev(J2,x)-ev(S,x),
             ev(J2,x)+v,ev(J3,x)+c4*v+a]
        raw=list(zip(*fixed,column(x,-ev(P,x)),rhs))
        return detA(raw),detA([list(r[:4])for r in raw[:4]])
    return locals()

def finish():
    g=rootbase()
    p,y,d,m,lam,sig,mu=[g[k]for k in ["p","y","d","m","lam","sig","mu"]]
    target6=g["target6"]; target7=g["target7"]; contact=g["contact"]
    lo,hi=F(19,50),F(39,100)
    sl,dl=map(sign,contact(A(lo))); sh,dh=map(sign,contact(A(hi)))
    assert sl*sh==-1 and dl==dh!=0
    for k in range(58):
        mid=(lo+hi)/2
        sg=sign(contact(A(mid))[0]); assert sg!=0
        if sg==sl:lo=mid
        else:hi=mid
    x12=ball(lo,hi); assert sign(contact(x12)[1])!=0
    assert x12>A(F(19,50)) and x12<A(F(39,100))
    pr=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-c2-two-anchor-twelve-old-rank-loss"/"replay.py"
    assert sha256(pr.read_bytes()).hexdigest()=="7ec408c29eb0bfb7f8dc1a9a751b7ac1990376307a41188e155a939e1ffdc393"
    spec=importlib.util.spec_from_file_location("old_rank_loss",pr)
    src=importlib.util.module_from_spec(spec); spec.loader.exec_module(src)
    D=src.fixture()
    pre=dict(D)
    for lab in ["X","h","qv","rows"]:pre[lab]=D[lab][:8]
    pre["pure"]=(1,8)
    assert src.census(pre)==85
    Ext=A(11).sqrt()+A(14).sqrt()
    def cast(z):
        c=A(0)
        for q in z.to_list():c=c*Ext+A(q)
        return c
    X=list(map(cast,pre["X"]))
    h=list(map(cast,pre["h"]))
    q=list(map(cast,pre["qv"]))
    def val(pol,x):
        e=A(0)
        for c in pol.rep.to_list():e=e*x+cast(c)
        return e
    f=[A(0)]*9
    ids=[0,3,4,5,6,7]
    Ck=[X[j]for j in ids]+[d]
    qs=[q[j]for j in ids]+[m]
    # The first six rows are the original scalar actions with anchor taps removed.
    R0=D["R0"]
    scalar=[d**(k+1)/(k+1)+m*val(D["G"](src.pto(src.t**k)),d) for k in range(6)]
    w9=solve([[x**k for x in Ck]for k in range(6)]+[qs],scalar+[m*val(R0,d)])
    for k,v in zip(ids+[8],w9):f[k]=v
    f[1]=m*(cast(D["Lr"])+d-cast(D["r"]))
    f[2]=m*cast(D["beta"])*(d-cast(D["r"]))
    assert live(f[1]) and live(f[2]) and live(w9[-2])
    X.append(d); h.append(A(0)); q.append(m)
    rows=[list(map(cast,li))for li in pre["rows"]]+[f]
    for mode,w in enumerate([p,y,x12]):
        ids=[0,3,4,5,6,7,8]+([9] if mode else [])+([10]if mode==2 else [])
        clocks=[X[i]for i in ids]+[w]
        marks=[q[i]for i in ids]+[A(0)]
        M=[[c**j for c in clocks]for j in range(6)]+[marks,[c*v for c,v in zip(clocks,marks)]]
        rhs=[w**(j+1)/(j+1)for j in range(6)]+[A(0),A(0)]
        if mode:
            M.append([c*c*v-mu*c**6 for c,v in zip(clocks,marks)])
            rhs.append(-mu*w**7/7)
        if mode==2:
            M.append([c**6 for c in clocks])
            rhs.append(w**7/7+target6(w))
        actual=solve(M,rhs)
        if mode:assert live(actual[-2])
        row=[A(0)]*(len(X)+1)
        for i,v in zip(ids+[len(X)],actual):row[i]=v
        X.append(w); h.append(A(0)); q.append(A(0)); rows.append(row)
    assert [len(r)for r in rows]==list(range(1,13))
    assert all(live(a-b)for i,a in enumerate(X)for k,b in enumerate(X[i+1:],i+1)if (i,k)!=(6,7))
    assert all(live(q[i])for i in (3,4,5,6,8)) and live(h[1]) and live(h[2])
    solve([[x**i for i in range(8)]+[g,x*g,v,x*v]for x,g,v in zip(X,h,q)])
    s=1-p
    tp=3*s
    assert all(live(tp-(1-X[i]))for i in (0,7,9,10,11))
    assert 0<s and 3*s<1
    print("original first-eight exactly retained, true low ninth solvable and live")
    print("two coupled non-tilted contacts: certified 2D contraction, distinct literal roots")
    print("actual final pure clock in (19/50,39/100), original 4- and 10-square pivots live")
    print("literal square P7+F6 rank twelve; old rho6=lam*Lambda and rho7=eta*L7+sig*Lambda")
    print("prospective proper shared head X=1-p and first off 3(1-p) both separated")
    return locals()
if __name__=="__main__":
    verify()
    finish()
