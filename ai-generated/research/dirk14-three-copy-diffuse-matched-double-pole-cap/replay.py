#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
from sys import argv

root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1]
def source(name, digest):
    dep = root / ("dirk14-three-copy-" + name)
    m = (dep / "SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest() == digest
    for line in m.decode().splitlines():
        h,n=line.split()
        assert sha256((dep/n).read_bytes()).hexdigest()==h
    p=dep/"replay.py"
    return p.read_text(), str(p)

gv_raw, gv_file=source("diffuse-generic-regular-sixth-cap",
                       "6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2")

head=gv_raw.split("xx=xs+[v]",1)[0]
exec(compile(head,gv_file,"exec"))

def normalized(P):
    return P/P.leading_coefficient()
def factors(P):
    return [(normalized(f),e) for f,e in P.factor()[1]]
def lcm_den(e):
    return e.a.d*e.b.d/e.a.d.gcd(e.b.d)
def pair(e):
    d=lcm_den(e)
    return e.a.n*(d/e.a.d),e.b.n*(d/e.b.d)
def cross(A0,B0):
    a0,a1=pair(A0)
    b0,b1=pair(B0)
    return a0*b1-a1*b0
def norm(e):
    return e.a*(e.a-e.b*l)+c*e.b*e.b
def only(P,Q):
    return all(not divmod(Q,F)[1] for F,m in factors(P))
def common_resultant(P,Q,idx):
    return P.resultant(Q,idx)
def subs_coeff(P,i,x):
    n=Z
    for ex,a0 in P.to_dict().items():
        ex1=tuple(h if j!=i else 0 for j,h in enumerate(ex))
        n+=K(ctx.from_dict({ex1:a0}))*x**ex[i]
    return n
def specialize(P,i,x):
    P=K(P)
    return subs_coeff(P.n,i,x)/subs_coeff(P.d,i,x)
def divs(P,Q):
    return not divmod(Q,P)[1]

fv=val(F4,v);pv=val(p,v)
b2=val(B2,v)/fv
b1=val(SC(p),v)-val(m0,v)+val(J(F4),v)/fv-b2*pv
j=val(J0,v)/v**3
s=g*val(S0,v)/v
d=g*(b1+2*b2*gv)/v

generic_D=d
r,u=K(pr),K(pu)
for m in (1,2,3):
    t=r**m/6
    a=(r**3/6-t)/(r-1); b=(r**3/3-r*r/2+t)/(r*(r-1))
    R0=[r-a-b,a,b]
    d3=lit([O,r],[3*O/2,(a+b*r**3-r**4/4)/t])
    m0=lit([O,r],[O/2,a/(6*t)+b])
    F3=hull([Z,O,r])
    g=(u*val(F3,u)/(m+1)-val(J(F3),u))/(val(d3,u)-1-r)
    xs=[Z,O,r,u];gs=[Z,O/6,t,g]
    R1=taps(xs,[u,u*u/2,u**3/3+g,u**4/4+g*val(d3,u)])
    assert dot(R1,gs)==g*val(m0,u)
    d4=lit(xs[1:],[9*O/5,(a+b*r**4-r**5/5)/t,(dot(R1,[x**4 for x in xs])-u**5/5)/g])
    m1=lit(xs[1:],[O/2,a/(6*t)+r*b,dot(R1,[x*h for x,h in zip(xs,gs)])/g])
    F4=hull(xs);p=lit(xs,gs)
    def SC(f):
        M=[]
        for a,D in zip(f,[[],[],[O],d3,d4]):M=add(M,sc(D,a))
        return M
    J0=sub(J(sh(p)),sh(J(p)))
    S0=add(sub(sub(SC(sh(p)),sh(SC(p))),m1),sh(m0))
    N0=mul(J(p),mul(S0,S0))
    N1=mul(mul(J0,S0),sub(SC(p),m0))
    NF=sub(mul(J(F4),S0),mul(J0,SC(F4)))
    NP=add(J0,mul(S0,p))
    E4=sub(mul(F4,sub(N0,N1)),mul(NF,NP))
    for x in (Z,Z,Z,Z,O,O,r,r,u,u):E4=divmonic(E4,x)
    assert len(E4)==3

    A4,B4,C4=E4[2],E4[1],E4[0]
    assert B4*B4==4*A4*C4
    v0=-B4/(2*A4)
    jj=val(J0,v0)/v0**3
    ss=g*val(S0,v0)/v0

    pv=val(p,v0);fv=val(F4,v0)
    b2=val(SC(F4),v0)/fv
    b1=val(SC(p),v0)-val(m0,v0)+val(J(F4),v0)/fv-b2*pv
    DD=g*(b1-2*b2*val(J0,v0)/val(S0,v0))/v0
    assert DD==specialize(generic_D.a,1,t)+g*specialize(generic_D.b,1,t)
    D2=(val(d3,u)-1-r)/val(F3,u)
    a2guard=D2.n
    nd=pr*pu if m>1 else pu*(pr+1)
    assert normalized(v0.n)==normalized(nd)
    guard=pr*pu*(pr-1)*(pu-1)*(pr-pu)*a2guard*v0.d
    if m in (1,3): guard*=pr+1
    for x in (jj,ss,DD):
        assert only(x.d,guard)
    F=jj.n.gcd(ss.n)
    assert only(F,guard*DD.n)
    rset,uset=[
        ([5,fmpq(1,5)],[fmpq(10,3),fmpq(2,3)]),
        ([fmpq(10,3),fmpq(3,10)],[fmpq(5,2),fmpq(3,4)]),
        ([3,fmpq(1,3)],[fmpq(12,5),fmpq(4,5)]),
    ][m-1]
    coeff_r=pr*(pr+1)
    coeff_u=pu
    for rr in rset: coeff_r*=pr-rr
    for uu in uset: coeff_u*=pu-uu
    A0,B0=jj.n/F,ss.n/F
    # Retain the proper r=-1 case for m=2,3 by checking it does not occur here.
    if m>=2:
         coeff_r=coeff_r/(pr+1)
    assert only(A0.resultant(B0,2),coeff_r)
    assert only(A0.resultant(B0,0),coeff_u)
    collision_count=0
    for rr in rset:
        for uu in uset:
            P={0:rr,2:uu}
            assert guard.subs(P)
            if not jj.n.subs(P) and not ss.n.subs(P):
                collision_count+=1
                rnum=v0.n.subs(P); rden=v0.d.subs(P)
                assert rden
                assert rnum==rden or rnum==rr*rden
    assert collision_count==2
    print(f"Matched degree {m}: common polar factors give the original zero discriminant; both residual hits are literal collisions.")
