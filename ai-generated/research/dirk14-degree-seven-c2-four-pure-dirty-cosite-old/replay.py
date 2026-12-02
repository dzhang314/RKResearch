#!/usr/bin/env python3
"""Exact four-pure old bank with a genuinely dirty second endpoint copy."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from sympy import Rational as Q

root=Path(__file__).resolve().parents[1]
old=root/"dirk14-degree-seven-c2-two-anchor-twelve-old-fixture"
assert sha256((old/"SHA256SUMS").read_bytes()).hexdigest()=="e225a06e53cfe2462457dc91228ff4dd9addabc204bd33a3520e0d345a4efc39"
sp=spec_from_file_location("prior",old/"replay.py")
mod=module_from_spec(sp); sp.loader.exec_module(mod)
co,O,Z=mod.co,mod.O,mod.Z
dot,J,ev,card=mod.dot,mod.J,mod.Pval,mod.card
def fixture():
    s=mod.fixture()
    P,G,L,R0,R1=[s[k]for k in ("P","G","L","R0","R1")]
    r,Lr,beta=s["r"],s["Lr"],s["beta"]
    sites=s["sites"]; qs=s["qs"]; t=mod.t; pto=mod.pto
    j8=co(Q(1,70)); j7=ev(P,O)
    assert j7==co(Q(1,35)) and j8 and (j7-j8)
    X=s["X"][:7]; h=s["h"][:7]; q=s["qv"][:7]
    A=[row[:] for row in s["rows"][:7]]
    W=[J(f,O)+j8*ev(G(f),O)for f in card(sites)]
    row8=[W[0],j8*(Lr+O-r),j8*beta*(O-r)]+W[1:]+[Z]
    X.append(O); h.append(Z); q.append(j8); A.append(row8)
    assert len(row8)==8 and row8[-1]==Z
    assert dot(row8,q)==j8*ev(R0,O)
    assert dot(row8,[u*v for u,v in zip(X,q)])==j8*ev(R1,O)
    d,m=s["X"][8],s["qv"][8]
    assert d==co(Q(15,16)) and m==co(Q(825,401408))
    W=[J(f,d)+m*ev(G(f),d)for f in card(sites+[d])]
    pre=dot(W,qs+[m])
    paid=(pre-m*ev(R0,d))/(j7-j8)
    row9=[W[0],m*(Lr+d-r),m*beta*(d-r)]+W[1:4]+[W[4]-paid,paid,W[5]]
    assert paid and W[4]-paid
    X.append(d);h.append(Z);q.append(m);A.append(row9)
    assert dot(row9,q)==m*ev(R0,d)
    assert dot(row9,[u*v for u,v in zip(X,q)])==m*ev(R1,d)
    for i in (7,8):
        for k in range(6):
            f=pto(t**k); y=X[i]
            assert dot(A[i],[x**k for x in X])==y**(k+1)/co(k+1)+q[i]*(ev(G(f),y)+L(f,y))
    print("True dirty second endpoint q=1/70, zero self, and live restored ninth co-site separation in Q(sqrt(14)).")
    ids=[0,3,4,5,6,7,8]
    for y in map(co,[Q(1,8),Q(1,3),Q(7,8)]):
        clk=[X[i]for i in ids]+[y]; f=[q[i]for i in ids]+[Z]
        C=[[u**k for u in clk]for k in range(6)]+[f,[u*v for u,v in zip(clk,f)]]
        rhs=[y**(k+1)/co(k+1)for k in range(6)]+[Z,Z]
        w=mod.solve(C,rhs)
        assert all(dot(a,w)==b for a,b in zip(C,rhs))
        row=[Z]*(len(X)+1)
        for i,v in zip(ids+[len(X)],w):row[i]=v
        A.append(row); X.append(y);h.append(Z);q.append(Z)
    assert [len(a)for a in A]==list(range(1,13))
    pure=tuple(i+1 for i in range(12)if not h[i] and not q[i])
    assert pure==(1,10,11,12)
    assert all(X[i]!=O for i in (0,9,10,11))
    assert X[6]==X[7]==O and q[6]!=q[7]
    result={"X":X,"h":h,"qv":q,"rows":A,"pure":pure}
    assert mod.census(result)==85
    cp=lambda k:[x**k for x in X]
    hp=lambda k:[x**k*g for x,g in zip(X,h)]
    qp=lambda k:[x**k*v for x,v in zip(X,q)]
    assert mod.rank([cp(k)for k in range(8)]+[hp(0),hp(1),qp(0),qp(1)])==12
    assert [mod.rank([hp(0),hp(1)]+[qp(k)for k in range(j)]) for j in (3,4,5)]==[5,6,7]
    print("Twelve original physical rows and 85 rooted profiles; four pure copies, no pure c=1, square actual degree-seven decoder.")
    return locals()
if __name__=="__main__":
    fixture()
