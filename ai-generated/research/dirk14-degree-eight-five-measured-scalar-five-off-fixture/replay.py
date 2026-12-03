from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-five-measured-scalar-off-count"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="d81c5b7ba02269755f9296da79556e5b07a68852d23e96b637a49f8454de73e1"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="c5e1a8f6bbca019b702e2336d3c1a47f6307d4ac1db4ef542ab269ef9b47ca42"
out=StringIO()
with redirect_stdout(out):
    a=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,hull,old,U,V=[a[k]for k in ("bb","Z","O","hull","old","U","V")]
eta=-5093*O/2000
Q=[u+eta*v for u,v in zip(U,V+[Z],strict=True)]
assert 0 in Q[4]-eta and Q[5]==O
def ball(x):
    return bb(x.numerator)/x.denominator
def peval(t):
    x=ball(t)
    ans=Z
    for c in reversed(Q):
        ans=ans*x+c
    return ans
def sign(v):
    if v>Z:
        return 1
    assert v<Z
    return -1
def isolate(left,right):
    a,b=Fraction(left),Fraction(right)
    s=sign(peval(a))
    assert sign(peval(b))==-s
    for _ in range(40):
        m=(a+b)/2
        if sign(peval(m))==s:
            a=m
        else:
            b=m
    assert b-a<Fraction(1,10**14)
    return ball(a).union(ball(b))
boxes=[(".025",".026"),(".308",".310"),(".464",".465"),(".766",".768"),(".980",".982")]
off=[isolate(x,y)for x,y in boxes]
assert all(Z<x<O for x in off)
sites=old+off
assert len(sites)==10
assert all(abs(x-y).lower()>bb(".018")for x,y in combinations(sites,2))
def integral(P):
    return sum((c/(j+1)for j,c in enumerate(P)), start=Z)
masses=[]
for i,x in enumerate(sites):
    q=sites[:i]+sites[i+1:]
    pivot=prod(x-y for y in q)
    assert 0 not in pivot
    masses.append(integral(hull(q))/pivot)
assert all(abs(m).lower()>bb(".005")for m in masses)
assert sum(m<Z for m in masses[:5])==2 and all(m>Z for m in masses[5:])
print("Five separated real off roots of the exact eta=-5093/2000 pencil, with 200 outward bisections.")
print("Ten distinct live scalar masses, two old negatives; all individual absolute masses >0.005.")
