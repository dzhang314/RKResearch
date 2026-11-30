"""Signed thirteen-site scalar attachment for the eight-old null-restore fold."""
import sys
from math import prod
from pathlib import Path

from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx
from sympy import Rational as Q

here=Path(__file__).resolve().parent
research=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parent
sys.path.insert(0,str(research/"dirk13-eighteen-repeated-pair-real"))
import replay as prev

ctx.dps=150
Z=A(0)
X=Poly([0,1])
b=lambda x:A(str(x))
moment=lambda p: p.integral()(A(1))
hull=Poly.from_roots


def nz(t):
    assert 0 not in t,t
    return t


def sign(t):
    return 1 if t>0 else -1 if t<0 else 0


def dot(row,p):
    return sum((v*x for v,x in zip(row,p)),Z)


def fit(t,v):
    return Poly(prev.sol([[a**j for j in range(len(t))] for a in t],v))


def box(P,lo,hi):
    l,r=Q(lo),Q(hi)
    sl=sign(P(b(l)))
    assert sl*sign(P(b(r)))==-1
    while r-l>Q(1,10**32):
        m=(l+r)/2
        sm=sign(P(b(m)))
        assert sm
        if sm==sl:
            l=m
        else:
            r=m
    l0,r0=b(l),b(r)
    t=(l0+r0)/2+A(0,((r0-l0)/2).upper())
    nz(P.derivative()(t))
    return t


a=prev.a
Y=[Z,b(1),b(a.r),b(1),b(a.u),b(a.z),prev.v]
G=[Z,b(a.g1),Z,b(a.g2),Z,Z,Z]
H=[Z,Z,b(a.hr),b(a.hd),b(a.hu),prev.hz,prev.hv]
kap=prev.kap
B,Q0,C,R=map(Poly,(prev.B,prev.T,prev.C,prev.R))
T=lambda p:prev.lam*Poly([p[3]])+B*p[4]+C*p[5]
feat=[[t**j for t in Y] for j in range(6)]+[G,H,[t*h for t,h in zip(Y,H)]]
rows=[[b(q.expand().coeff(a.k,0))+b(q.expand().coeff(a.k,1))*prev.hz
       for q in row]+[Z] for row in a.rows]


def target(t,g,h):
    return [t,t*t/2,t**3/3+g,t**4/4+b(Q(3,2))*g+prev.lam*h,
            t**5/5+b(Q(9,5))*g+B(t)*h,t**6/6+2*g+C(t)*h,
            g/2+h,Q0(t)*h,R(t)*h]


rows+=[prev.sol(feat[:7],target(Y[-1],G[-1],H[-1])[:7])]
assert all(0 in dot(row,p)-v for row,t,g,h in zip(rows,Y,G,H)
           for p,v in zip(feat,target(t,g,h)))
print("63 inherited literal low comparisons on the attached seven physical reverse rows")

eta=b(Q(61,100))
nodes=prev.Ypre
height=prev.Gpre
x=[eta*t for t in nodes]
E=hull(x)
B3=hull([b(1),b(Q(2,3)),b(Q(1,3))])
W=X*B3
I=[moment(W*X**j) for j in range(9)]
ell=[t/(nz(v)*prod(nz(t-u) for j,u in enumerate(nodes) if j!=i0))
     for i0,(t,v) in enumerate(zip(nodes,height))]
R0=[moment(W*E*X**j) for j in range(5)]
A0=Mat([[I[i+j] for j in range(4)]+[-dot(ell,[t**i for t in x]),
                                    -dot(ell,[y*t**i for y,t in zip(nodes,x)])]
        for i in range(5)] + [R0[:4]+[Z,Z]])
nz(A0.det())
z=list(A0.solve(Mat([[-I[i+4]] for i in range(5)]+[[-R0[4]]])))
L=Poly(z[:4]+[b(1)])
alpha,beta=z[4:]
U=lambda t:eta**3*(alpha+beta*t/eta)
f=[box(L,l,r) for l,r in [(".0701",".0703"),(".2517",".2520"),
                          (".3591",".3595"),(".8902",".8906")]]
allx=[Z,*x,*f,b(Q(1,3)),b(Q(2,3)),b(1)]
assert len(allx)==13
for j,t in enumerate(allx):
    for u in allx[:j]:
        nz(t-u)
O=W*E*L
assert 0 in moment(O)
mass=[]
cofactor=[]
for j,t in enumerate(allx):
    PP=hull([u for i,u in enumerate(allx) if j!=i])
    m=nz(moment(PP))
    cofactor.append(m)
    mass.append(nz(m/nz(PP(t))))
proper=range(1,11)
hf={j:nz(allx[j]*nz(U(allx[j]))/cofactor[j]) for j in proper}
for j,v in enumerate(height,1):
    assert 0 in hf[j]-v
assert all(0 in dot(mass,[t**j for t in allx])-b(Q(1,j+1)) for j in range(14))
err=-15*moment(X*O)
nz(err)
print("four strict real filler brackets; thirteen distinct signed live masses, cofactor matches, exact scalar degree thirteen")
print("normalized order-fifteen scalar witness",err.str(15))

# A true eighth row after the seven given physical rows needs this
# determinant before any higher moment test. No division by its self
# or either marked surplus is used.
idx=[0,1,2,4,5,6]
p0=fit([Y[j] for j in idx],[H[j]+kap*G[j] for j in idx])
p1=fit([Y[j] for j in idx],[Y[j]*H[j]+kap*G[j] for j in idx])
assert all(0 in p0(y)-h-kap*g and 0 in p1(y)-y*h-kap*g
           for y,g,h in zip(Y,G,H))
for j in range(6,11):
    t=allx[j]/eta
    h=hf[j]
    E0,E1=h-p0(t),t*h-p1(t)
    V0=h*(Q0(t)+kap-T(p0)(t))-p0.integral()(t)
    V1=h*(R(t)+kap-T(p1)(t))-p1.integral()(t)
    q=nz(V0*E1-V1*E0)
    if j<10:
        nz(B3(allx[j]))
        nz((B3*B3).derivative()(allx[j]))
    print("true eighth cleared determinant at unused label",j,q.str(12))
