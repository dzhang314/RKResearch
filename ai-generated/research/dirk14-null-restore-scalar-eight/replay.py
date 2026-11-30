"""An actual eighth row by a continuous, nonpolar scalar-attachment branch."""
from contextlib import redirect_stdout
from io import StringIO
import runpy
from pathlib import Path
from types import SimpleNamespace

with redirect_stdout(StringIO()):
    m=SimpleNamespace(**runpy.run_path(str(Path(__file__).resolve().parent.parent /
        "dirk14-null-restore-scalar-seven" / "replay.py")))
A,Mat,Poly,Q,prev=m.A,m.Mat,m.Poly,m.Q,m.prev
b,nz,sign,box,dot=m.b,m.nz,m.sign,m.box,m.dot
X,Z,W=m.X,m.Z,m.W
mom,hull=m.moment,m.hull
Y,H,ell=m.nodes,m.height,m.ell
I=[mom(W*X**j) for j in range(10)]
AA=[dot(ell,[t**j for t in Y]) for j in range(6)]
BB=[dot(ell,[t**(j+1) for t in Y]) for j in range(6)]
g0=Mat([[I[i+j] for j in range(4)] for i in range(4)])
nz(g0.det())
g0=g0.inv()
base=list(g0*Mat([[-v] for v in I[4:8]]))


def attached(e):
    ua=[e**j*t for j,t in enumerate(AA)]
    ub=[e**j*t for j,t in enumerate(BB)]
    la=list(g0*Mat([[t] for t in ua[:4]]))
    lb=list(g0*Mat([[t] for t in ub[:4]]))
    A0,A1=[dot(I[i:i+4],la)-ua[i] for i in (4,5)]
    B0,B1=[dot(I[i:i+4],lb)-ub[i] for i in (4,5)]
    C0,C1=[-I[i+4]-dot(I[i:i+4],base) for i in (4,5)]
    det=nz(A0*B1-A1*B0)
    a=(C0*B1-C1*B0)/det
    b0=(A0*C1-A1*C0)/det
    L=Poly([x+a*y+b0*z for x,y,z in zip(base,la,lb)]+[b(1)])
    site=[e*t for t in Y]
    E=hull(site)
    return L,a,b0,site,E


def cofactor(E,L,t):
    return mom(W*E*Poly([sum(L[j]*t**(j-i-1) for j in range(i+1,5))
                         for i in range(4)]))


def compare(e,L,a,b0,site,E,t):
    c=nz(cofactor(E,L,t))
    y=t/nz(e)
    h=nz(t*e**3*nz(a+b0*y)/c)
    E0,E1=h-m.p0(y),y*h-m.p1(y)
    V0=h*(m.Q0(y)+m.kap-m.T(m.p0)(y))-m.p0.integral()(y)
    V1=h*(m.R(y)+m.kap-m.T(m.p1)(y))-m.p1.integral()(y)
    return V0*E1-V1*E0,V0,E0,h


tubes=[(".063",".066"),(".18",".29"),(".34",".46"),(".88",".90")]


def value(q):
    e=b(q)
    L,a,b0,site,E=attached(e)
    t=box(L,*tubes[0])
    return compare(e,L,a,b0,site,E,t)[0]


lo,hi=Q(".6275"),Q(".628")
assert sign(value(lo))==1 and sign(value(hi))==-1
for _ in range(62):
    md=(lo+hi)/2
    sg=sign(value(md))
    assert sg
    if sg==1:
        lo=md
    else:
        hi=md
assert sign(value(lo))==1 and sign(value(hi))==-1
e=b(lo).union(b(hi))
L,a,b0,site,E=attached(e)
Lm,*_=attached(b((lo+hi)/2))
fs=[]
for tube in tubes:
    t=box(Lm,*tube)+A(0,b("1e-14").upper())
    assert b(tube[0]) < t.lower() and t.upper() < b(tube[1])
    assert sign(L(t.lower()))*sign(L(t.upper()))==-1
    nz(L.derivative()(t))
    fs.append(t)
xs=[Z,*site,*fs,b(Q(1,3)),b(Q(2,3)),b(1)]
assert len(xs)==13
for i,t in enumerate(xs):
    for u in xs[:i]:
        nz(t-u)

# Guards are uniform on the parameter interval, not only at endpoints.
Omega=W*E*L
assert 0 in mom(Omega)
for t in xs:
    div=Poly([sum(Omega[j]*t**(j-k-1) for j in range(k+1,14)) for k in range(13)])
    c=nz(mom(div))
    nz(c/nz(div(t)))
for t in xs[1:11]:
    nz(a+b0*t/e)
for t in fs[1:]:
    nz((m.B3*m.B3).derivative()(t))  # any of these can serve the later restore column
error=nz(-15*mom(X*Omega))
D,V0,E0,h=compare(e,L,a,b0,site,E,fs[0])
assert 0 in D
d=V0/nz(E0)
y=fs[0]/e
target=m.target(y,Z,h)
self=[y**j for j in range(6)]+[Z,h,y*h]
tap=prev.sol(m.feat[:7],[v-d*x for v,x in zip(target[:7],self[:7])])+[d]
assert all(0 in dot(tap,list(v)+[x])-z for v,x,z in zip(m.feat,self,target))
print("eighth branch exact IVT: guarded scale bracket",e.str(21),"and site",fs[0].str(17))
print("uniform live scalar masses, fill roots, actual self surplus and restore pivots")
print("72 literal scalar and marked reads through eight physical rows")
print("strict scalar order-fifteen witness on this same branch",error.str(13))
