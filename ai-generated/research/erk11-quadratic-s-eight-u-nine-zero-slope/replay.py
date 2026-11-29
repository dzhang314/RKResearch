"""Zero first mixed slope on the large cross factor; exact + directed real."""
from pathlib import Path
from itertools import combinations
from flint import fmpq_mpoly_ctx,fmpq_poly as P,fmpq as F,ctx,arb,arb_poly
import runpy

assert __debug__
path=Path(__file__).resolve().parents[1]/"erk11-quadratic-s-eight-u-nine-mixed"/"replay.py"
up=runpy.run_path(str(path))
model,qguard=up["build"](False)
axis,spec=up["axis"],up["spec"]
PC=up["PC"]
C39=next(a for a,k in model[2].factor()[1] if a.degrees()==(39,38))
Hnorm=model[1]
CX=fmpq_mpoly_ctx.get(("r","y","X"))
r,y,X=CX.gens()
Y=1-X;A=6*r*r-16*r+12;E=A-6*y*y;N=2*A+6*y*(2*r-3)
Q=12*(2*r-3+2*y)*Y**2+3*E*Y-N*y
R=E*(X-1)+N*y
K=Y*(Y-y);H=X*(X-r)
W=-K*R*(2*Y-y)
def primitive(p):
    return CX.from_dict({(a,b,k+1):v/(k+1) for (a,b,k),v in p.to_dict().items()})
def integral(p,j=0):
    d={}
    for (a,b,c),v in p.to_dict().items():d[a,b,0]=d.get((a,b,0),0)+v/(c+j+1)
    return CX.from_dict(d)
def reduce(p):
    assert p.degrees()[2]==0
    return PC.from_dict({(i,j):v for (i,j,k),v in p.to_dict().items()})
J=integral(W)-primitive(W)
I=primitive(Q*H)
M=integral(J*I)
mu=integral(I*Q*K*R)
a=[integral(Q*Q*K*R*H,j) for j in range(2)]
b=[integral(J*Q*H,j) for j in range(2)]
g0,g1=map(reduce,(a[1]*M-mu*b[1],mu*b[0]-a[0]*M))
assert g0.degrees()==g1.degrees()==(12,13)
x=P([0,1]);b75=x-F(3,4);b15=x-F(3,2);p=x*x-F(8,3)*x+2
def gg(ps):
    a,*zs=ps
    for b in zs:a=a.gcd(b)
    return a
assert gg([spec(z,F(3,4)) for z in (g0,g1,C39)])==b75**5
assert gg([spec(z,F(3,2)) for z in (g0,g1,C39)])==1
p_axes=[]
for j,small in enumerate((b15*p**13,x**26)):
    rr=[axis(g0.resultant(z,1-j),j) for z in (g1,C39)]
    assert [a.degree() for a in rr]==([236,727] if j==0 else [235,724])
    part,rem=divmod(rr[0].gcd(rr[1]),small*b75**25)
    assert not rem and part.degree()==135 and part.gcd(part.derivative())==1
    p_axes.append(part)
assert p_axes[1](0)!=0 and p_axes[1](F(3,4))!=0
print("Zero first slope: exact 135-degree axes after boundary factors; r=3/2 fibre gcd 1, r=3/4 forces y=3/4.")
def roots(p):
    zz=p.complex_roots()
    assert len(zz)==p.degree() and all(k==1 for _,k in zz)
    q=[z for z,k in zz]
    assert all(z.imag.is_zero() or not z.imag.contains(0) for z in q)
    assert all(not a.overlaps(b) for a,b in combinations(q,2))
    return sorted((z.real for z in q if z.imag.is_zero()),key=lambda z:z.mid())
def pre(p,y):
    d=p.to_dict()
    yp=[y**j for j in range(p.degrees()[1]+1)]
    rows=[[] for _ in range(p.degrees()[0]+1)]
    for (i,j),v in d.items():
        rows[i].append((j,v))
    return arb_poly([sum(v*yp[j] for j,v in row) for row in rows])
ctx.prec=512
rr,yy=roots(p_axes[0]),roots(p_axes[1])+[arb(F(3,4))]
assert len(rr)==11 and len(yy)==12
counts=[0]*4
for y in yy:
    tests=[pre(z,y) for z in (g0,g1,C39,Hnorm)]
    for r in rr:
        hits=[i for i,p in enumerate(tests) if not p(r).contains(0)]
        assert hits
        counts[hits[0]]+=1
assert sum(counts)==132
print("All 132 possible real width pairs fail a strict directed enclosure.")
print("First strict witnesses (coefficient 0, coefficient 1, cross factor, second norm):",counts)
