"""Exact original fibre product, degree ledger and a literal chronology merge."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import prod
from os import environ
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent
dep=here.parent/"erk12-f11-five-eval-distinct-live-order12-veto"
if not dep.exists():
    dep=Path(environ["RK_RESEARCH_DIR"])/dep.name
m=(dep/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((dep/n).read_bytes()).hexdigest()==h

X=S.Symbol("X")
I=lambda z:sum(c/S.Integer(k+1) for (k,),c in S.Poly(z,X).terms())
old=list(map(S.Rational,("0","1/7","2/5","3/4","6/5")))
K=prod(X-u for u in old)
V=list(map(S.Rational,("-1/2","1/9","1/3","2/3","8/7")))
M=K*prod(X-u for u in V)
assert I(M)
V.append(I(X*M)/I(M))
q=S.Rational(6,7)
R=V+[q]
S0=old+R
assert len(set(S0))==12 and len(V)==6
W={}
for x in S0:
    pol=prod(X-y for y in S0 if x!=y)
    W[x]=I(pol)/pol.subs(X,x)
assert W[q]==0 and all(W[x]!=0 for x in V)
assert all(sum(w*x**k for x,w in W.items())==S.Rational(1,k+1)for k in range(12))
lr=(S.Rational(9,11),-S.Rational(9,11))
s=old[1]
N=lambda a:prod(a-y for y in R)
Nd={x:prod(x-y for y in R if x!=y)for x in R}
P=lambda x:3*(x-s)-W[s]*N(s)
alph={x:P(x)/((x-s)*Nd[x]) for x in R}
assert alph[q]!=0
U=(alph[q]/lr[0],S.Integer(0))
assert sum(a*u for a,u in zip(lr,U,strict=True))==alph[q]
assert all(sum(a*x**m for x,a in alph.items())==W[s]*s**m for m in range(6))
p=lambda x:2*x+1
v={x:p(x)/(K.subs(X,x)*Nd[x]) for x in R}
vpair=(S.Rational(5,9),v[q]-S.Rational(5,9))
gam={x:v[x]*alph[x]/W[x] for x in V}
gam[q]=sum(a*u for a,u in zip(vpair,U,strict=True))
Z={x:(x-s)*Nd[x]*gam[x] for x in R}
assert all((x-q)*W[x]*K.subs(X,x)*Nd[x]*Z[x]==(x-q)*p(x)*P(x) for x in R)
print("true fibre product with zero pooled weight but nonzero pure actuator mass; undivided interpolation passes")

for j in range(3):
    assert 6-(4-j)==2+j
    assert 1+j+1+3-j==5 and 5+3+j+3-j==11
    assert j+1+4-j==5 and 5+2+j+4-j==11
    for k in range(6):
        assert sum(x**k/Nd[x] for x in R)==0
a=S.symbols("h0:7")
y=S.symbols("y")
poly=sum(c*X**i for i,c in enumerate(a))
Npol=N(X)
J=(X-y)*poly-a[6]*Npol
assert S.Poly(J,X).degree()<=6
assert S.expand(J.subs(X,y)+a[6]*Npol.subs(X,y))==0
print("cost-one/two/three degree budgets and original inactive-site evaluation pass")

# Two equal padded incoming rows 1 and 3 with actual later reads of both.
A=[[],[F(2,7)],[F(2,3),F(-1,3)],[F(2,7),F(0),F(0)],
   list(map(F,("3/8","-1/2","6/7","4/5")))]
b=list(map(F,("1/9","-2/5","3/10","2/5","7/12")))
A2=[A[0],A[1],A[2],[A[4][0],A[4][1]+A[4][3],A[4][2]]]
b2=[b[0],b[1]+b[3],b[2],b[4]]
levels=[[],[()]]; records=[(1,())]
def forms(n,k=0):
    if n==0:
        yield ()
    else:
        for j in range(k,len(records)):
            sz,t=records[j]
            if sz>n:
                break
            for u in forms(n-sz,j):
                yield (t,)+u
for n in range(2,13):
    v=list(forms(n-1))
    assert len(set(v))==len(v)
    levels.append(v)
    records.extend((n,t) for t in v)
assert len(records)==7813
def evaluate(A,b):
    @lru_cache(None)
    def stage(t):
        ts=[stage(u)for u in t]
        return [prod(sum(a*v for a,v in zip(row,y)) for y in ts)
                for row in A]
    return [sum(a*v for a,v in zip(b,stage(t),strict=True))for _,t in records]
assert evaluate(A,b)==evaluate(A2,b2)
print("literal strict row fusion preserves all 7813 rooted weights with actual later reads and canceled pooled mass")
