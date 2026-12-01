"""Literal rational eleven-old degree-seven bank, with a genuine dirty last row."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import json

from sympy import Matrix, Poly, Rational as Q, diff, symbols

s,z,X=symbols("s z X")
O,I=Q(0),Q(1)
r=Q(17,100)
root=Path(__file__).resolve().parent.parent/"dirk14-moving-old-jacobi-ten"
data=json.loads((root/"old8.json").read_text())
def ev(coeff,x):
    a=O
    for z in reversed(coeff):
        a=a*x+z
    return a
def rf(pair):
    p,q=[list(map(Q,a)) for a in pair]
    den=ev(q,r)
    assert den!=0
    return ev(p,r)/den
C=[rf(a) for a in data["c"]]
A=Matrix([[rf(a) for a in row] for row in data["A"]])
V=lambda f:Matrix([f(c) for c in C])
h=A*V(lambda c:c*c)-V(lambda c:c**3/3)
dirty=[i for i,v in enumerate(h) if v!=0]
assert dirty==[1,2,3,4,6]
quiet=[i for i in range(8) if i not in dirty]
assert quiet==[0,5,7]
def nuisance(c,h,n):
    if n<4:
        return []
    return [h*c**j for j in range(n-3)]+([h*h] if n==7 else [])
def represent(v,n):
    if n<4:
        assert list(v)==[O]*8
        return O
    assert all(v[i]==0 for i in quiet)
    m=Matrix([nuisance(C[i],h[i],n) for i in dirty])
    p,free=m.gauss_jordan_solve(v[dirty,:])
    assert not free
    return sum(c*y for c,y in zip(list(p),nuisance(s,z,n)))

# Actual read of the nine independent low input columns on the original eight.
TS=[s**(j+1)/(j+1)+represent(A*V(lambda c:c**j)-V(lambda c:c**(j+1)/(j+1)),j+2)
    for j in range(6)]
RS=[represent(A*Matrix([c**j*a for c,a in zip(C,h)]),j+5) for j in range(3)]
assert TS[:3]==[s,s*s/2,s**3/3+z]
print("Original low elementary reads admit the true graded formal profiles through size seven.")

newx,newy,newz=map(Q,("2/5","3/5","9/10"))
height=Q(1,37)
cn=C+[newx,newy,newz]
hn=list(h)+[O,O,height]
feat=lambda c,hh:[c**j for j in range(8)]+[hh*c**j for j in range(3)]
Vn=Matrix([feat(c,h) for c,h in zip(cn,hn)])
assert Vn.det()!=0
ix=[0,1,2,3,4,5,8,9,10]
def taps(rows,target):
    m=Vn[rows,ix]
    assert m.det()!=0
    w=m.T.inv()*Matrix(target)
    row=[O]*11
    for i,u in zip(rows,list(w)):
        row[i]=u
    return row

raw=[list(A[i,:])+[O]*3 for i in range(8)]
for i in (8,9):
    x=cn[i]
    raw.append(taps(list(range(8))+[i],[x**(j+1)/(j+1) for j in range(6)]+[O]*3))
raw.append(taps(list(range(9)),[p.subs({s:newz,z:height}) for p in TS+RS]))
a=Q(4,5)
A=a*Matrix(raw)
C=[a*c for c in cn]
H=[a**3*h for h in hn]
F=Matrix([feat(c,h) for c,h in zip(C,H)])
D=F.inv()[:8,:]
col=lambda f:Matrix([f(c) for c in C])
assert A*col(lambda c:I)==col(lambda c:c)
assert A*col(lambda c:c*c)-col(lambda c:c**3/3)==Matrix(H)
assert all(A[i,j]==0 for i in range(11) for j in range(i+1,11))
quiet=[i for i,h in enumerate(H) if not h]
assert quiet==[0,5,7,8,9] and H[-1]!=0
for i in quiet:
    assert (Matrix([[C[i]**j for j in range(8)]])*D)==Matrix([[int(i==j) for j in range(11)]])
    assert all((A*col(lambda c:c**j))[i]==C[i]**(j+1)/(j+1) for j in range(6))
    for j in range(3):
        assert (A*Matrix([c**j*h for c,h in zip(C,H)]))[i]==0
print("Literal causal 11-old matrix with five evaluation copies, unweighted dirty row live, and true degree-seven feature inverse.")

def act(p):
    a=O
    for (i,j),coef in Poly(p,s,z).terms():
        if coef:
            assert (j==0 and i<=5) or (j==1 and i<=2)
            a+=coef*(TS[i] if not j else RS[i])
    return a
@cache
def parts(n,k=1):
    return [()] if not n else [(j,*a) for j in range(k,n+1)for a in parts(n-j,j)]
levels=[[]]
reads=[]
fm=[]
vals=[]
gam=[]
F6,F7=[],[]
for n in range(1,8):
    levels.append([])
    for m in parts(n-1):
        for tt in product(*[combinations_with_replacement(levels[k],m.count(k))for k in sorted(set(m))]):
            tags=[i for group in tt for i in group]
            g=n*prod(gam[i] for i in tags)
            qn=Matrix([prod((reads[j][k] for j in tags),start=I) for k in range(11)])
            model=Poly(prod((fm[j] for j in tags),start=I),s,z)
            assert all((j==0 and i==n-1 and t==Q(n,g))
                       or (j==1 and 0<=i<=n-4) or (j==2 and i==0 and n==7)
                       for (i,j),t in model.terms())
            physical=col(lambda c:Q(n,g)*c**(n-1))
            df=qn-physical
            assert all(qn[k]==a**(n-1)*model.eval({s:cn[k],z:hn[k]}) for k in range(11))
            assert all(df[k]==0 for k in quiet)
            if n<=6:
                assert D*df==Matrix([O]*8)
                F6.append(df)
            F7.append(df)
            levels[n].append(len(gam))
            gam.append(g)
            reads.append(A*qn)
            fm.append(act(model.as_expr()) if n<=6 else None)
assert len(gam)==85
assert Matrix.hstack(*F6).rank()==3 and Matrix.hstack(*F7).rank()==5
print("All 85 original literal rooted profiles exactly through size seven; actual F6/F7 ranks 3/5 with the dirty last row.")

def pol(v):
    return sum(k*(1-X)**i for i,k in enumerate(D*v))
E=[pol(Matrix([c**3*h for c,h in zip(C,H)])),pol(Matrix([h*h for h in H]))]
B=prod(X-(1-C[i]) for i in quiet)
ea=[Poly(e,X) for e in E]
quot=[p.exquo(Poly(B,X)) for p in ea]
assert quot[0].gcd(quot[1]).degree()==0
assert Matrix([[f.nth(i) for i in range(8)] for f in ea]).rank()==2
assert max(p.degree() for p in ea)==7
assert Matrix.hstack(*(D*v for v in F7)).rank()==2
assert all(Poly(pol(v),X).rem(Poly(B,X)).is_zero for v in F7)
print("True size-seven residual is a two-plane in B5 P2, genuinely with no common sixth root and a live degree-seven axis.")

# The last dirty row carries two actual free high reads, and they add a
# polynomial direction outside the residual two-plane.
U=pol(Matrix([O]*10+[I]))
assert Poly(U,X).rem(Poly(B,X)).is_zero
assert Matrix([[Poly(f,X).nth(i) for i in range(8)] for f in E+[U]]).rank()==3
assert all((D*col(lambda c:c**j))[k]==int(k==j) for k in range(8) for j in range(8))
for k in (6,7):
    assert all((D*v)[k]==0 for v in F6)
print("Two true causal high controls at the unweighted dirty row shift K6/K7 along an independent B5 P2 direction.")
