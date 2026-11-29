"""Exact ordinary-pivot rejection when the affine trace correction is zero."""
from itertools import combinations
from pathlib import Path
import runpy
from flint import fmpq_mpoly_ctx,fmpq_poly as P,fmpq as F,ctx,acb,acb_poly
assert __debug__
up=runpy.run_path(str(Path(__file__).resolve().parents[1]/'erk11-quadratic-s-eight-u-nine-mixed'/'replay.py'))
polys,_=up['build'](False)
axis,spec,PC=up['axis'],up['spec'],up['PC']
C=fmpq_mpoly_ctx.get(('r','y','X'))
r,y,X=C.gens()
Y=1-X;A=6*r*r-16*r+12;E=A-6*y*y;N=2*A+6*y*(2*r-3)
Q=12*(2*r-3+2*y)*Y**2+3*E*Y-N*y
R=E*(X-1)+N*y
K=Y*(Y-y);H=X*(X-r)
W=-K*R*(2*Y-y)
def primitive(p):
    return C.from_dict({(a,b,k+1):v/(k+1) for (a,b,k),v in p.to_dict().items()})
def integral(p,j=0):
    co={}
    for (a,b,k),v in p.to_dict().items():
        co[a,b,0]=co.get((a,b,0),0)+v/(k+j+1)
    return C.from_dict(co)
def reduce(p):
    assert p.degrees()[2]==0
    return PC.from_dict({(i,j):v for (i,j,k),v in p.to_dict().items()})
J=integral(W)-primitive(W)
m0,m1,m2,m3=[reduce(integral(Q*K*R*H,j)) for j in range(4)]
D=m0*m2-m1*m1;S=m0*m3-m1*m2;T=m1*m3-m2*m2
n=[reduce(integral(J*H,j)) for j in range(4)]
Z=[D*n[j+2]-S*n[j+1]+T*n[j] for j in range(2)]
assert [z.degrees() for z in Z]==[(13,14),(13,14)]
Z.append(polys[0]);assert Z[2].degrees()==(34,36)
x=P([0,1]);l=x-F(3,4);one=x-1;quad=x*x-F(8,3)*x+2
low=[(x-F(3,2))*one*l**25*quad**23,x**52*one*l**25]
residual=[]
for j in (0,1):
    projections=[axis(Z[0].resultant(q,1-j),j) for q in Z[1:]]
    assert [p.degree() for p in projections]==([288,732] if j==0 else [287,730])
    p,rem=divmod(projections[0].gcd(projections[1]),low[j])
    assert not rem and p.degree()==89 and p.gcd(p.derivative())==1
    assert p.gcd(low[j])==1
    residual.append(p)
pr,py=residual
assert spec(Z[0],F(3,4)).gcd(spec(Z[1],F(3,4))).gcd(spec(Z[2],F(3,4)))==l**5
assert spec(Z[0],F(3,2)).gcd(spec(Z[1],F(3,2))).gcd(spec(Z[2],F(3,2)))==1
print('Both exact zero-trace projection axes have one degree-89 factor after the listed boundary factors.')
print('Direct r=3/4 and r=3/2 specializations: (y-3/4)^5 and 1.')
a0,a1=[reduce(integral(J*Q*H,j)) for j in range(2)]
guard=(D,a0*T-a1*S)
g_r,g_y=[axis(guard[0].resultant(guard[1],1-j),j) for j in (0,1)]
assert g_r.degree()==g_y.degree()==238
assert not (g_r%pr or g_y%py)
assert pr.gcd(P([D.to_dict().get((i,D.degrees()[1]),0) for i in range(D.degrees()[0]+1)]))==1
assert sorted((p.degree(),m) for p,m in g_y.factor()[1])==[(1,2),(1,24),(1,24),(89,1),(99,1)]
def roots(p):
    rr=p.complex_roots()
    assert len(rr)==p.degree() and all(k==1 for a,k in rr)
    boxes=[a for a,k in rr]
    assert all(a.imag.is_zero() or not a.imag.contains(0) for a in boxes)
    return boxes
def prepare(p):
    co=p.to_dict()
    a=[[] for _ in range(p.degrees()[0]+1)]
    for (i,j),v in co.items():
        a[i].append((j,v))
    return a,p.degrees()[1]
def at_y(data,y):
    pp,n=data
    yp=[y**j for j in range(n+1)]
    return acb_poly([sum(v*yp[j] for j,v in row) for row in pp])
ctx.prec=512
rs=sorted((a for a in roots(pr) if a.imag.is_zero()),key=lambda a:a.real.mid())
ys=[];cand=[]
for q,k in g_y.factor()[1]:
    take=q.degree()==89 or q(F(3,4))==0
    if q.degree()==89:
        assert q.gcd(py).degree()==89
    box=roots(q)
    if take:
        cand.extend(len(ys)+j for j,a in enumerate(box) if a.imag.is_zero())
    ys+=box
assert len(ys)==191 and len(rs)==17 and len(cand)==18
assert all(not a.overlaps(b) for a,b in combinations(ys,2))
check=[list(map(prepare,t)) for t in (guard,Z)]
g=[tuple(at_y(p,y) for p in check[0]) for y in ys]
z={j:tuple(at_y(p,ys[j]) for p in check[1]) for j in cand}
for i,r in enumerate(rs):
    exact=[j for j,q in enumerate(g) if all(p(r).contains(0) for p in q)]
    candidate=[j for j in cand if all(p(r).contains(0) for p in z[j])]
    assert len(exact)==1 and candidate==exact and ys[exact[0]].imag.is_zero()
    print(f'Real width {i}: unique jointly finite D=0 match in isolated y box {exact[0]}.')
print('17 exact D=0 matches; all other 289 real pairs strictly rejected.')
