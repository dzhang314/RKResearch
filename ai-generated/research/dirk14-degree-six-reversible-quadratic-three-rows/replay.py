"""Strict IVT for the actual third chronological reverse row."""
from pathlib import Path
import sys

rootdir=Path(__file__).resolve().parent.parent/"dirk14-degree-six-reversible-quadratic-old-root"
sys.path.insert(0,str(rootdir))
from gate import add, division, divided_integral, ev, hull, interpolation, moment, mul, scale
from root import I,O,Q,out

Q2,B,C=out["Q"],out["B"],out["C"]
lo,hi=map(Q,(".023882288",".023882293"))
order=(1,6,2)


def dot(w,v):
    return sum((a*b for a,b in zip(w,v)),O)


def affine(v,x,y,t):
    return v[0]+(t-x)*(v[1]-v[0])/(y-x)


def fixture(u):
    head=[Q("-23/100")+i*Q("147/1000") for i in range(9)]
    head[2]=u
    H8=hull(head[:2]+head[3:])
    def attach(L):
        Om=mul(B,L)
        return division(add(mul(Om,C),scale(divided_integral(Om,[I]),-1)),Q2)[1]
    u0=(lo+hi)/2
    F0,F1,F2=[attach([O]*j+H8) for j in range(3)]
    a0=[x-u0*y for x,y in zip(F1,F0)]
    b0=[x-u0*y for x,y in zip(F2,F1)]
    a=[x-(u-u0)*y for x,y in zip(a0,F0)]
    b=[x-(u-u0)*y for x,y in zip(b0,F1)]
    assert abs(a[1])>Q("1e-5")
    z0=b0[1]/a0[1]
    z=z0+(u-u0)*(z0*F0[1]-F1[1])/a[1]
    tau=b[0]-z*a[0]
    assert -Q(".389")<z<-Q(".388")
    new=[z]+head
    sites=out["sites"]+new
    assert all(abs(p-q)>Q(".053") for i,p in enumerate(sites) for q in sites[:i])
    assert all(abs(ev(Q2,t))>Q(".011") for t in sites)
    OmMinus=[hull(sites[:j]+sites[j+1:]) for j in range(len(sites))]
    M=[moment(v)+tau for v in OmMinus]
    assert all(0 not in m for m in M)
    w=[m/ev(P,t) for P,t,m in zip(OmMinus,sites,M)]
    assert all(abs(t)>Q("1e-11") for t in w)
    assert all(abs(t)<Q("1/2") for t in w)
    gp=[ev(Q2,x)/m for x,m in zip(new,M[5:])]
    clocks=[new[j] for j in order]
    x,y,z=clocks
    lam=x*x/(2*gp[order[0]])
    assert 0 not in lam
    g=[lam*gp[j] for j in order]
    for c in g:
        assert abs(c)>Q("1e-4")
    first=[[x,O,O]]
    b=(y*y/2-g[1])/(y-x)
    first.append([b,y-b,O])
    p2=[t*t for t in clocks]
    T2=[(dot(w0,p2)-t**3/3)/v for w0,t,v in zip(first,clocks,g)]
    R0=[dot(w0,g)/v for w0,v in zip(first,g)]
    t2=affine(T2,x,y,z)
    third=[]
    for j,t in enumerate(clocks):
        n=hull(clocks[:j]+clocks[j+1:])
        k=scale(n,I/ev(n,t))
        primitive=sum((v*z**(i+1)/(i+1) for i,v in enumerate(k)),O)
        third.append(primitive+g[2]*(k[1]+t2*k[2]))
    defect=dot(third,g)-g[2]*affine(R0,x,y,z)
    return defect,clocks,g,first+[third],tau


dl=fixture(lo)[0]
dh=fixture(hi)[0]
assert dl < -Q("1.2e-10") < Q("1.2e-10") < dh
d,clocks,g,A,tau=fixture(lo.union(hi))
assert 0 in d
assert all(abs(A[i][i])>Q(".06") for i in range(3))
print("Strict opposite actual Ahat(g) third-row signs with live scalar, chronological, and cofactor guards on the whole interval.")

for j in range(6):
    p=[t**j for t in clocks]
    target=[dot(A[i],p)-t**(j+1)/(j+1) for i,t in enumerate(clocks)]
    if j<=1:
        assert all(0 in v-(g[i] if j else O) for i,v in enumerate(target))
        continue
    target=[v/b for v,b in zip(target,g)]
    tail=interpolation(clocks[:2 if j==2 else 3],target[:2 if j==2 else 3])
    assert all(0 in ev(tail,t)-v for t,v in zip(clocks,target))
for j in range(4):
    p=[g[i]*t**j for i,t in enumerate(clocks)]
    target=[dot(w,p)/b for w,b in zip(A,g)]
    tail=interpolation(clocks[:2 if j==0 else 3],target[:2 if j==0 else 3])
    assert all(0 in ev(tail,t)-v for t,v in zip(clocks,target))
assert tau < O
print("At the exact IVT zero, three physical reverse rows pay all 30 scalar/marked low reads with the original degrees.")
