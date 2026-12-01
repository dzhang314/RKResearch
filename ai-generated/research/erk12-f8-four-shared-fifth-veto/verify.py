"""Guarded universal fifth-row determinant: only its top two coefficients are needed."""
from pathlib import Path
from hashlib import sha256
from runpy import run_path
import os
import sympy as S
prev=Path(os.getenv('RK_EARLY_GATES_PACKET',str(Path(__file__).resolve().parent.parent/'erk12-f8-four-shared-early-gates')))
assert sha256((prev/'MANIFEST.sha256').read_bytes()).hexdigest()=='920ca7f00cc97fa9f894c2b3903e53369dd93a3d5f5d9ea3aa19df54fb1fbaed'
for line in (prev/'MANIFEST.sha256').read_text().splitlines():
    h,f=line.split()
    assert sha256((prev/f).read_bytes()).hexdigest()==h
run_path(str(prev/'moving.py'))
k,u,e,z=S.symbols('k u e z')
Q=S.Rational
eq=lambda f,g=0:S.cancel(f-g)==0
def top(d,phi,f,g,claim=None):
    assert all(eq(sum(a*b for a,b in zip(a0,f[1:],strict=True))) for a0 in (d[1:5],phi[1:5]))
    assert all(eq(sum(a*b for a,b in zip(a0,g[1:],strict=True))) for a0 in (d[1:5],phi[1:5]))
    assert f[4]==0 and g[4]!=0
    Af=S.factor(sum(f[m]*phi[m+1]/(m+1)for m in range(1,4)))
    Bf=S.factor(sum(f[m]*phi[m+2]/(m+1)for m in range(1,4))-e*Af)
    Ag=S.factor(sum(g[m]*phi[m+1]/(m+1)for m in range(1,5)))
    high=Ag*u*u
    low=Af*u*u+Bf*u
    I=lambda f:sum(a*u**(m+1)/(m+1)for m,a in enumerate(f))
    M=S.Poly(I(g)*low-I(f)*high,u)
    l7,l6=map(S.factor,(M.nth(7),M.nth(6)))
    assert l7!=0 and eq(l6,-(e+2)*l7)
    if claim is not None:assert eq(l7,claim)
    return Af,l7

D=[0,S.Integer(1)]
for j in range(1,5):
    D.append(S.factor(-(j+1)*k*D[-1]/(1-(j+1)*k)))
A=[0]+[S.factor(D[j+1]-D[j])for j in range(1,5)]+[z]
B=S.Matrix([[D[1],D[2]],[A[1],A[2]]])
assert eq(B.det(),-2*k*k/((2*k-1)**2*(3*k-1)))
f0,f1=(B.inv()*S.Matrix([-D[3],-A[3]])).applyfunc(S.factor)
g0,g1=(B.inv()*S.Matrix([-D[4],-A[4]])).applyfunc(S.factor)
Af,l7=top(D,A,[0,f0,f1,1,0],[0,g0,g1,0,1])
assert eq(Af,12*k**5/((2*k-1)*(3*k-1)**2*(4*k-1)**2*(5*k-1)))
print('generic live k: exact nonzero degree-seven coefficient and saturated fifth root = fourth receiver')

for kk,D,ff,gg,ll in [
    (Q(1,2),[0,0,1,3,6,10],[0,1,-1,Q(1,3),0],[0,0,Q(1,2),-Q(2,3),Q(1,4)],Q(1,60)),
    (Q(1,3),[0,0,0,1,4,10],[0,1,0,0,0],[0,0,6,-4,1],Q(1,10))]:
    for j in range(1,5):
        assert (1-(j+1)*kk)*D[j+1]+(j+1)*kk*D[j]==0
    A=[0]+[D[j+1]-D[j]for j in range(1,5)]+[z]
    assert S.Matrix([D[1:5],A[1:5]]).rank()==2
    top(D,A,ff,gg,ll)
    print('exceptional',kk,'retains the same exact degree-seven law and forbidden fifth root')
