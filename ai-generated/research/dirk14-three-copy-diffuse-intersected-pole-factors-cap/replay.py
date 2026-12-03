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
V7,=[f for f,m in factors(lcm_den(v)) if f.total_degree()==7]
jn=[f for f,m in factors(norm(j).n) if f.total_degree()==7]
sn=[f for f,m in factors(norm(s).n) if f.total_degree()==7]
C7,=[f for f in jn if f in sn]
J7,=[f for f in jn if f not in sn]
R9,=[f for f,m in factors(norm(s).n) if f.total_degree()==9]
D10=(pr**3*(pr-2)*(pu-1)+(12*pr*pt-6*pt)*(pu-pr))
phys=pr*pt*pu*(pr-1)*(pu-1)*(pr-pu)*D10*V7
for e in (j,s,d):
    assert only(lcm_den(e),phys)
    assert only(norm(e).d,phys)

assert R9 in [f for f,m in factors(lcm_den(gv))]
L1=pr-6*pt;L2=pr**2-6*pt;L3=pr**3-6*pt
assert only(norm(j).n,pu*L2*L3*C7*J7)
assert only(norm(s).n,pu*L2*L3*C7*R9)
A3=pr**3-18*pr**2*pt+72*pr*pt-60*pt
B3=pr**3-fmpq(6,5)*pr**2+fmpq(3,10)*pr-fmpq(3,5)*pt
C4=pr**4+30*pr**3*pt-72*pr**2*pt+30*pr*pt+36*pt**2
first=J7.resultant(R9,2)
actual_cross=cross(j,s)
overall=first.gcd(J7.resultant(actual_cross,2)).gcd(R9.resultant(actual_cross,2))
assert only(overall,L3*A3*B3*C4)
print("The true joint-pole orientations reduce to the two linear-height relations and one quadratic-height relation.")

RR=K(pr); UU=K(pu); TT=K(pt)
GEO=phys*L1*L2*L3
def sp(X,S0):
    for I,F in S0:
        X=specialize(X,I,F)
    return K(X)
def evalk(e,S0,k0):
    return sp(e.a,S0)+sp(e.b,S0)*k0
def coeff_lin(P,i):
    zero=K(P.subs({i:0}))
    one=K(P.subs({i:1}))-zero
    # Remains in actual base coordinate algebra, not only tested evaluation.
    assert P==zero.n+ctx.gens()[i]*one.n
    return zero,one
def shape(S0):
    return sp(K(GEO),S0)
def check_finite(D0,q):
    assert only(D0,q.n*q.d)
def two_roots(S0,idx):
    ll=sp(l,S0);cc=sp(c,S0)
    f=(K(ctx.gens()[idx])**2+ll*K(ctx.gens()[idx])+cc).n
    ff=factors(f)
    assert len(ff)==2
    assert all(m==1 for q,m in ff)
    roots=[]
    guard=shape(S0)
    for poly,m in ff:
        a0,a1=coeff_lin(poly,idx)
        assert only(a1.n,guard.n*guard.d)
        k0=-a0/a1
        check_finite(k0.d,guard)
        assert k0*k0+ll*k0+cc==0
        roots.append(k0)
    return roots
def fixed_main(S0,fresh):
    guard=shape(S0)
    outcomes=[]
    for H in two_roots(S0,1):
        j0=evalk(j,S0,H);s0=evalk(s,S0,H);d0=evalk(d,S0,H);v0=evalk(v,S0,H)
        for X in (j0,s0,d0,v0):
            check_finite(X.d,guard)
        prior=[K(0),K(1),RR,fresh]
        diff=K(1)
        for val0 in prior:
            diff*=v0-val0
        if not diff:
            outcomes.append('identical collision')
            continue
        assert j0 or s0
        poly=j0.n.gcd(s0.n)
        assert only(poly,guard.n*guard.d*H.n*diff.n*d0.n)
        outcomes.append('guarded poles')
    assert sorted(outcomes)==['guarded poles','identical collision']
    print("A secondary parametric root can satisfy both original comparisons only at a collision or at zero signed discriminant.")

def guard_for_main(n,P,Q,F,uo):
    assert divs(F,P) and divs(F,Q)
    assert only(P.gcd(Q),pr*(pr-1)*F)
    a0,a1=coeff_lin(F,2)
    assert -a0/a1==uo
    assert a0.n.gcd(a1.n).is_constant()
    for z0,m in factors(a1.n):
        assert z0.total_degree()<=1
    return a1.n

FA=pr**2-fmpq(5,3)*pr*pu-fmpq(5,3)*pr+fmpq(10,3)*pu
FB=pr*pu-(pr+pu)/2+fmpq(3,10)
PA=pr**3-fmpq(11,45)*pr**2*pu-fmpq(52,9)*pr**2+fmpq(17,9)*pr*pu+fmpq(25,3)*pr-fmpq(10,3)*pu
PB=pr**2*pu-fmpq(5,2)*pr**2-fmpq(17,30)*pr*pu+fmpq(26,15)*pr+fmpq(11,150)*pu-fmpq(3,10)
charts=[
    ("A",RR**3/(6*(3*RR**2-12*RR+10)),RR*(3*RR-5)/(5*(RR-2)),PA,FA),
    ("B",RR*(10*RR**2-12*RR+3)/6,(5*RR-3)/(5*(2*RR-1)),PB,FB),
]
for tag,ts,us,Paux,Fmain in charts:
    P,Q=(sp(K(Q0),[(1,ts)]).n for Q0 in (J7,R9))
    F=P.gcd(Q)
    pil=guard_for_main(tag,P,Q,Fmain,us)
    fixed_main([(1,ts),(2,us)],us)
    P1,Q1=P/F,Q/F
    assert only(P1,pr*(pr-1)*Paux) and divs(Paux,P1)
    residual=P1.resultant(Q1,2)
    a0,a1=coeff_lin(Paux,2)
    assert residual.gcd(a1.n).is_constant()
    uaux=-a0/a1
    decision=[]
    for G,m in factors(residual):
        if divs(G,pr*(pr-1)):
            continue
        SS=[(1,ts),(2,uaux)]
        guard=shape(SS)
        if divs(G,guard.n):
            assert not divs(G,guard.d)
            decision.append("original guard")
            continue
        xj0=sp(j.a,SS);xj1=sp(j.b,SS)
        assert not divs(G,xj1.n)
        assert not any(divs(G,X.d) for X in (xj0,xj1,guard))
        kr=-xj0/xj1
        assert not divs(G,kr.d)
        h=kr**2+sp(l,SS)*kr+sp(c,SS)
        xS=evalk(s,SS,kr)
        assert not any(divs(G,X.d) for X in (h,xS))
        if not divs(G,h.n):
            decision.append("third equation")
            continue
        if not divs(G,xS.n):
            decision.append("opposite root")
            continue
        vr=evalk(v,SS,kr)
        assert not divs(G,vr.d)
        vd=vr*(vr-1)*(vr-RR)*(vr-uaux)
        assert divs(G,vd.n)
        decision.append("clock collision")
    assert sorted(decision)==["clock collision","opposite root","original guard","original guard"]
    print(f"{tag}: finite auxiliary factors give two original guards, one different-root defect, and one true collision.")

W=pr*pu-fmpq(3,5)*pu**2-2*pr+pu
assert only(J7.resultant(C4,1),pr*(pr-1)*W)
rrs=UU*(3*UU-5)/(5*(UU-2))
SS0=[(0,rrs)]
Cp,Jp,Sp=[sp(K(X),SS0).n for X in (C4,J7,R9)]
G=Cp.gcd(Jp)
assert normalized(G)==normalized(Cp.gcd(Sp))
FL=pt*(pu-2)**3+pu**4/50-pu**3/30
assert normalized(G)==normalized(FL)
res=(Cp/G).resultant(Jp/G,1).gcd((Cp/G).resultant(Sp/G,1))
assert only(res,pu*(pu-2)*(3*pu-5)*(3*pu**2-10*pu+10))
tcs=UU**3*(5-3*UU)/(150*(UU-2)**3)
SS=SS0+[(1,tcs)]
assert 4*sp(c,SS)==sp(l,SS)**2
k0=-sp(l,SS)/2
guard=shape(SS)
check_finite(k0.d,guard)
assert evalk(v,SS,k0)==UU
print("Quadratic-height case: the other quotient-resultant roots are guarded or nonreal, and the actual live third root forces v=u.")
