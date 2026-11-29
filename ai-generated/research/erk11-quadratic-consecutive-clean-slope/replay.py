"""Exact zero-slope projection, plus certified squares in all real ordered widths."""
from itertools import combinations
from math import prod
from pathlib import Path
import runpy
from flint import fmpq_mpoly_ctx, fmpq_poly, fmpq, arb_poly, arb, ctx

assert __debug__
runpy.run_path(str(Path(__file__).with_name("earliest.py")))
F=fmpq
P=fmpq_poly
PC=fmpq_mpoly_ctx.get(("r","y","X"))
r,y,X=PC.gens()
Y=1-X
A=6*r*r-16*r+12
E=A-6*y*y
N=2*A+6*y*(2*r-3)
R=E*(X-1)+N*y
Q=12*(2*r-3+2*y)*Y**2+3*E*Y-N*y
H=X*(X-r)
K=Y*(Y-y)
theta=1-y
def integral(p,j=0):
    z={}
    for (a,b,k),c in p.to_dict().items():
        z[a,b,0]=z.get((a,b,0),0)+c/(k+j+1)
    return PC.from_dict(z)
def primitive(p,j=0):
    return PC.from_dict({(a,b,k+j+1):c/(k+j+1) for (a,b,k),c in p.to_dict().items()})
def backwards(p):
    return integral(p)-primitive(p)
a0,a1=[integral(backwards(-K*R*(2*Y-y))*Q*H,j) for j in range(2)]
b0,b1=[integral(backwards(K**2)*Q*H,j) for j in range(2)]
w=[integral(Q*H*K*R,j) for j in range(4)]
D=w[0]*w[2]-w[1]**2
S=w[0]*w[3]-w[1]*w[2]
T=w[1]*w[3]-w[2]**2
A0=D*a1*a1-S*a1*a0+T*a0*a0
assert A0.degrees()==(20,22,0)
# Audit the tempting but dependent second adjacent-edge read exactly.
l=S-(1+theta)*D
k0=l*S+(theta*D-T)*D
k1=-l*D
L0=D*(E*D**2*b1+k0*w[1])+T*k1*w[0]
L1=D*(-E*D**2*b0-k0*w[0]+k1*w[1])-S*k1*w[0]
assert D and not L0%D and not L1%D
L0,L1=L0//D,L1//D
assert a0*L0+a1*L1==0
print("Live-slope width calibration bidegree (20,22); the tempting extra edge read has identically zero cross.")
def one(p,j):
    d=p.to_dict()
    assert all(all(v==0 for i,v in enumerate(k) if i!=j) for k in d)
    return P([d.get(tuple(i if a==j else 0 for a in range(3)),0)
              for i in range(p.degrees()[j]+1)])
def spec(p,j,b):
    d={}
    for k,c in p.to_dict().items():
        a=list(k);a[j]=0;a=tuple(a)
        d[a]=d.get(a,0)+c*b**k[j]
    return PC.from_dict(d)
def monic(p):
    return p/p[p.degree()]
R75=P([-F(3,4),1])
x=P([0,1])
quad=P([2,-F(8,3),1])
assert one(spec(a0,0,F(3,4)),1).gcd(one(spec(a1,0,F(3,4)),1)) == R75**2
axes=[]
for j,extra in enumerate((quad**2,x**4)):
    p=one(a0.resultant(a1,1-j),j)
    q,m=divmod(monic(p),R75**4*extra)
    assert not m and q.degree()==40 and q.gcd(q.derivative())==1
    axes.append(q)
print("Exact zero-slope projections: degree 40 on each axis after the positive quadratic, y=0 and r/y=3/4 factors.")
def roots(p):
    z=p.complex_roots()
    assert len(z)==p.degree() and all(k==1 for _,k in z)
    a=[e for e,k in z]
    assert all(e.imag.is_zero() or not e.imag.contains(0) for e in a)
    assert all(not u.overlaps(v) for u,v in combinations(a,2))
    return sorted((z.real for z in a if z.imag.is_zero()),key=lambda z:z.mid())
def ev(p,a,b):
    h=p.to_dict()
    return arb_poly([sum(v*b**k for (i,k,l),v in h.items() if i==i0)
                     for i0 in range(p.degrees()[0]+1)])(a)
ctx.prec=512
rr=roots(axes[0])
yy=sorted(roots(axes[1])+[arb(F(3,4))],key=lambda z:z.mid())
assert len(rr)==4 and len(yy)==5
assert all(p<q for p,q in zip(yy,yy[1:]))
Xn=arb_poly([0,1]);Yn=1-Xn
def poly(nodes):
    return prod((Xn-z for z in nodes),start=arb_poly([1]))
def it(p,j=0):
    return sum(v/(i+j+1) for i,v in enumerate(p))
def ip(p,j=0):
    return arb_poly([0]*(j+1)+[v/(i+j+1) for i,v in enumerate(p)])
done=[]
for i,r in enumerate(rr):
    for j,y in enumerate(yy):
        if any(not ev(p,r,y).contains(0) for p in (a0,a1)):
            continue
        ee,nn=ev(E,r,y),ev(N,r,y)
        assert not ee.contains(0)
        t=nn/ee
        v,th=1-t*y,1-y
        q=12*(2*r-3+2*y)*Yn**2+3*ee*Yn-nn*y
        assert q.degree()==2 and not q[2].contains(0)
        disc=q[1]**2-4*q[0]*q[2]
        assert disc>0
        ra,rb=[(-q[1]+d*disc.sqrt())/(2*q[2]) for d in (-1,1)]
        hw=q*poly([arb(0),arb(1),r,th,v])
        m=[it(hw,k) for k in range(4)]
        d=m[0]*m[2]-m[1]**2
        assert not d.contains(0)
        si=(m[0]*m[3]-m[1]*m[2])/d
        ta=(m[1]*m[3]-m[2]**2)/d
        dis=si**2-4*ta
        assert dis>0
        a,b=[(si+d*dis.sqrt())/2 for d in (-1,1)]
        signs=[]
        for s,u in ((a,b),(b,a)):
            xs=[arb(0),r,s,u,v,th,arb(1),ra,rb]
            assert all(not (a-b).contains(0) for a,b in combinations(xs,2))
            Kx=[it(poly(xs[:k]+xs[k+1:])) for k in range(9)]
            assert all(not a.contains(0) for a in Kx)
            weights=[Kx[k]/prod(a-b for b in xs[:k]+xs[k+1:]) for k,a in enumerate(xs)]
            ar=Kx[1]*(-ip(q,2)(r))/r
            bs=(Kx[2]*(r*ip(q,1)(s)-ip(q,2)(s))/s-ar)/(s-r)
            values=[x*(ar+bs*(x-r))/p for x,p in zip(xs,Kx)]
            square=sum(w*f*f for w,f in zip(weights,values))
            assert not square.contains(0)
            signs.append(square.str(15))
        print(f"({i},{j}): directed paid squares in both orders {signs[0]}, {signs[1]}.")
        done.append((i,j))
assert done==[(0,1),(1,4),(2,3),(3,0)]
print("All eight ordered widths fail the f-square; the other 16 real pairs fail calibration.")
