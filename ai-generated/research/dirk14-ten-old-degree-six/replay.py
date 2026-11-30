"""An exact ten-old degree-six decoder with a thin true seventh residual."""
from functools import cache
from itertools import product, combinations_with_replacement
from math import prod
from pathlib import Path
import json
from sympy import (QQ, Poly, CRootOf, Rational as Q, Matrix,
                   factor, integrate, oo, symbols)
from sympy.polys.matrices import DomainMatrix

X=symbols('X')
pack=json.loads(Path(__file__).with_name('old8.json').read_text())
A8=Matrix([[Q(t) for t in r]for r in pack['A']]);c8=Matrix([Q(t) for t in pack['c']])
h8=A8*c8.applyfunc(lambda x:x*x)-c8.applyfunc(lambda x:x**3/3)
features=Matrix.hstack(*(c8.applyfunc(lambda x:x**j)for j in range(7)),
    *(Matrix([h*x**j for h,x in zip(h8,c8)])for j in range(3)))
assert features.rank()==8
p,q=[sum(v[j]*X**j for j in range(7))for v in features.nullspace()]
S=2112*X**6-19008*X**5+61860*X**4-88641*X**3+53130*X**2-5376*X-4088
J=lambda z:integrate(z,X)
assert factor(p*J(q)-q*J(p)+X**4*(X-2)*(X-1)*S/34292160)==0
S0=Poly(S,X)
assert S0.is_irreducible and S0.count_roots(-oo,0)==1
assert S0.count_roots(-Q(21,104),-Q(1,5))==1
root=CRootOf(S,0)
K=QQ.algebraic_field(root);x=K.from_sympy(root)
z,u=K.zero,K.one
hide=K.from_sympy
c=[hide(v) for v in c8]+[x,3*u]
h=[hide(v) for v in h8]+[z,z]
vpow=lambda a,j:u if j==0 else a**j
dot=lambda a,b:sum((v*w for v,w in zip(a,b)),z)
mat=lambda a,b:[[dot(v,t)for t in zip(*b)]for v in a]
dm=lambda a:DomainMatrix(a,(len(a),len(a[0])),K)
Jv=lambda t:[t**(j+1)/(j+1) for j in range(7)]
F=[[vpow(t,j)for j in range(7)]+[g*vpow(t,j)for j in range(3)] for t,g in zip(c,h)]
inv=dm(F).inv().to_list()
D=inv[:7]
A=[[hide(v) for v in r]+[z,z]for r in A8.tolist()]+mat([Jv(x),Jv(3*u)],D)
assert A[8][9]==z
assert all(A[i][j]==z for i in range(10)for j in range(i+1,10))
assert all(dot(A[i],[u]*10)==c[i]for i in range(10))
assert all(dot(A[i],[t*t for t in c])-c[i]**3/3==h[i]for i in range(10))
print("isolated real ninth clock, literal causal ten-row degree-six feature inverse")

evals=[0,5,7,8,9]
assert len(set(c[i] for i in evals))==5
assert all(h[i]==z for i in evals)
for i in evals:
    assert mat([[vpow(c[i],j)for j in range(7)]],D)[0]==[u if k==i else z for k in range(10)]
print("five true evaluation copies on every old vector")
nuisance=[[g*vpow(t,j)for t,g in zip(c,h)]for j in range(3)]
for v in nuisance:assert all(dot(w,v)==z for w in D)
B6=[t**6 for t in c]
deltas=[]
for i in evals:
    delta=dot(A[i],B6)-c[i]**7/7
    mismatch=[a-b for a,b in zip(A[i],mat([Jv(c[i])],D)[0])]
    assert mismatch==[delta*t for t in D[6]]
    deltas.append(delta)
assert all(deltas[j]==z for j in (0,3,4))
assert all(deltas[j]!=z for j in (1,2))
print("three literal integration copies; the other two are exact leading-coordinate defects")
print("leading-coordinate defects at 1 and 2:",*[K.to_sympy(deltas[j]) for j in (1,2)])

@cache
def parts(n,k=1):
    return [()] if not n else [(j,*p)for j in range(k,n+1)for p in parts(n-j,j)]

levels=[[]];taps=[];gam=[]; F6=[];F7=[];Z7=[];nchecks=0
for n in range(1,8):
    levels.append([])
    for p0 in parts(n-1):
        for tt in product(*[combinations_with_replacement(levels[k],p0.count(k))for k in sorted(set(p0))]):
            tt=[j for part in tt for j in part]
            g=n*prod(gam[j] for j in tt)
            vals=[prod((taps[j][i]for j in tt),start=u)for i in range(10)]
            basis=[(n*u/g)*vpow(t,n-1) for t in c]
            er=[a-b for a,b in zip(vals,basis)]
            assert all(er[i]==z for i in evals)
            image=[dot(w,er)for w in D]
            if n<=6:
                assert all(v==z for v in image)
                F6.append(er)
            else:
                Z7.append(image)
            F7.append(er)
            levels[n].append(len(gam));gam.append(g);taps.append([dot(w,vals)for w in A])
            nchecks+=1
assert nchecks==85
assert dm(F6).rank()==3 and dm(F7).rank()==5 and dm(Z7).rank()==2
print("85 actual rooted stage profiles: dim F6=3, dim F7=5, dim Z7=2")
print("the grade-seven residual is exactly the five-copy monic hull times P1")
