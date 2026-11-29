"""Exact factor projections plus matched complex guard geometry; FLINT 0.9.0."""
from pathlib import Path
from itertools import combinations
import runpy
from flint import acb,ctx

assert __debug__
prior=Path(__file__).resolve().parents[1]/"erk11-quadratic-s-eight-u-nine-mixed"/"replay.py"
m=runpy.run_path(str(prior))
pols,Cguard=m['build'](False)
G,H,C=pols
P,F,axis,spec,gcd=(m[k] for k in ('UP','F','axis','spec','gcd'))
Z=m['s0']
assert C%Z**3==0
F7=next(f for f,k in (C//Z**3).factor()[1] if f.degrees()==(7,7))
x=P([0,1]);L=x-F(3,4);Q=x*x-F(8,3)*x+2
assert Cguard.degrees()==(24,24)
assert gcd([spec(z,F(3,4)) for z in (F7,G,H)])==L**3
axes=[]
for j,alt in enumerate(((Q**12,Q**8),(x**24,x**16))):
    p,q=[axis(F7.resultant(a,1-j),j) for a in (G,H)]
    assert [a.degree() for a in (p,q)]==[364,874]
    R,rem=divmod(p.gcd(q),L**42*alt[0])
    assert not rem and R.degree()==200 and R.gcd(R.derivative())==1
    Cj=axis(F7.resultant(Cguard,1-j),j)
    assert Cj.degree()==246
    assert Cj/Cj[Cj.degree()] == L**30*alt[1]*R
    axes.append(R)
Rr,Ry=axes
lc=F7.to_dict()
assert Rr.gcd(P([lc.get((j,7),0) for j in range(8)]))==1
assert Ry(0)!=0 and Ry(F(3,4))!=0
print("Small cross factor: exact P200 axes for both norms and for the jointly feasible Q-contact guard.")
print("At r=3/4 actual projected gcd is (y-3/4)^3; finite contact leading-degree guard is gcd 1.")

def roots(p):
    vals=p.complex_roots()
    assert len(vals)==p.degree() and all(k==1 for _,k in vals)
    z=[a for a,_ in vals]
    assert all(a.imag.is_zero() or not a.imag.contains(0) for a in z)
    assert all(not a.overlaps(b) for a,b in combinations(z,2))
    return z
def prepare(p):
    d=p.to_dict()
    z=[[] for _ in range(p.degrees()[0]+1)]
    for (i,j),v in d.items():
        z[i].append((j,v))
    return z,max(j for i,j in d)
def eval_at(pre,r,y):
    p,k=pre
    ypow=[y**i for i in range(k+1)]
    z=acb(0)
    for row in reversed(p):
        z=z*r+sum(a*ypow[j] for j,a in row)
    return z

ctx.prec=512
rs=sorted((a for a in roots(Rr) if a.imag.is_zero()),key=lambda a:a.real.mid())
ys=roots(Ry)+[acb(0),acb(F(3,4))]
assert len(rs)==22 and len(ys)==202 and sum(z.imag.is_zero() for z in ys)==24
assert all(not a.overlaps(b) for a,b in combinations(ys,2))
pg,p1,p2,pc=list(map(prepare,(F7,G,H,Cguard)))
allreg=0
for i,r in enumerate(rs):
    charts=[];contacts=[]
    for j,y in enumerate(ys):
        if not eval_at(pg,r,y).contains(0):
            continue
        if eval_at(pc,r,y).contains(0):
            contacts.append(j)
        if y.imag.is_zero() and y!=0 and eval_at(p1,r,y).contains(0) and eval_at(p2,r,y).contains(0):
            charts.append(j)
    assert len(contacts)==1 and charts==contacts
    j,=contacts
    assert ys[j].imag.is_zero()
    allreg+=len(charts)
    print(f"{i:2d}: unique exact clean/virtual contact in y box {j:2d}; "
          f"r={r.real.str(13)}, y={ys[j].real.str(13)}.")
assert allreg==22
print("22 exact real contact matches; 484 other real projected pairs strictly rejected.")
print("The large (39,38) factor is not treated.")
