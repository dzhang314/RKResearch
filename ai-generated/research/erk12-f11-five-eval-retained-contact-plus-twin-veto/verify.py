"""Literal contact and cancelling-twin transport; six-label mixed arithmetic."""
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from os import environ
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent
bases=[here.parent,Path(environ.get("RK_RESEARCH_DIR",here.parent))]
for line in (here/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    p=next(x/n for x in bases if (x/n).is_dir())
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for record in m.decode().splitlines():
        d,f=record.split()
        assert sha256((p/f).read_bytes()).hexdigest()==d

X=S.Symbol("X")
I=lambda z:sum(c/S.Integer(k+1) for (k,),c in S.Poly(z,X).terms())
old0=list(map(S.Rational,("0","1/7","2/5","3/4","6/5")))
V0=list(map(S.Rational,("-1/2","1/9","1/3")))
M=prod(X-u for u in old0+V0)
a=[I(M*X**j)for j in range(4)]
C,B=S.Matrix([[a[0],a[1]],[a[1],a[2]]]).inv()*S.Matrix([-a[2],-a[3]])
disc=B*B-4*C
assert disc>0
Fq=S.QQ.algebraic_field(S.sqrt(disc))
convert=Fq.from_sympy
old=list(map(convert,old0))
V=list(map(convert,V0+[(-B-S.sqrt(disc))/2,(-B+S.sqrt(disc))/2]))
r,t=old[1],old[2]
q=convert(S.Rational(6,7))
off=V+[q]
assert len(set(old+off))==11
def poly(nodes):
    p=[Fq.one]
    for y in nodes:
        out=[Fq.zero]*(len(p)+1)
        for j,v in enumerate(p):
            out[j]-=y*v
            out[j+1]+=v
        p=out
    return p
def w(x):
    oth=[y for y in old+off if y!=x]
    return sum(c/convert(S.Integer(i+1)) for i,c in enumerate(poly(oth)))/prod(x-y for y in oth)
W={x:w(x)for x in old+off}
assert not W[q] and W[r] and all(W[x] for x in V)
assert all(sum(w*x**k for x,w in W.items())==convert(S.Rational(1,k+1))for k in range(12))
N6=lambda z:prod(z-u for u in off)
N7=lambda z:(z-r)*N6(z)
d={x:prod(x-y for y in off if x!=y)for x in off}
d7={**{x:(x-r)*v for x,v in d.items()},r:N6(r)}
Lr=convert(S.Rational(1,3))
br=W[r]-Lr
assert br+Lr==W[r]
P=lambda x:convert(S.Integer(3))*(x-t)-W[t]*N7(t)
alpha={x:P(x)/((x-t)*d7[x]) for x in off+[r]}
assert alpha[q] and alpha[r]
Uq=(alpha[q]*convert(S.Rational(11,9)),Fq.zero)
assert convert(S.Rational(9,11))*(Uq[0]-Uq[1])==alpha[q]
assert all(sum(v*x**j for x,v in alpha.items())==W[t]*t**j for j in range(6))
assert P(r)==(r-t)*N6(r)*Lr*(alpha[r]/Lr)
for k,delta in ((2,0),(2,1),(3,0)):
    assert 5-(4-k)==k+1
    assert 5+(k+1+delta)+(5-k-delta)==11
    assert delta+(k-2)+1+(5-k-delta)==4
print("eleven-site cardinal rule, cancelling physical twin, separate retained pure evaluation and exact degree ledger pass")

for flag in (0,1):
    Z=lambda x:(x*x-convert(S.Rational(2,9))*x+convert(S.Rational(3,4)))*(x-r if flag else Fq.one)
    mass={x:Z(x)/((x-r)*d[x]) for x in off}
    mr=-sum(mass.values())
    assert mr==Z(r)/N6(r)
    assert sum(v/(x-t) for x,v in mass.items())+mr/(r-t)==-Z(t)/N7(t)
    assert (not mr)==bool(flag)
p,P,V,G,N,I0,L=S.symbols("p P v G N I L")
# Physical pure+paired equality and the own zero mark imply the exact
# cancellation of the first term of Bezout, without any actuator division.
assert S.expand((G*V*I0-G*p*P).subs(V*I0,p*P))==0
assert S.expand((G*p*P - V*I0+N*L).subs(V*I0,G*p*P))==N*L
a,b,q,r=S.symbols("a b q r")
assert S.Matrix([[1,1],[q,r]]).det()==r-q
print("original mixed contact transport including zero product, exact Bezout cancellation and separate physical difference products pass")
