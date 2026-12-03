"""Exact degree/support dispatch and cold reproduction of the contact ratios."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import prod
from os import environ
from pathlib import Path
from subprocess import check_output
from sys import executable
import sympy as S

here=Path(__file__).resolve().parent
roots=[here.parent,Path(environ.get("RK_RESEARCH_DIR",here.parent))]
def locate(n):
    return next(p/n for p in roots if (p/n).is_dir())

for line in (here/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    p=locate(n)
    a=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(a).hexdigest()==h
    for record in a.decode().splitlines():
        hd,f=record.split()
        assert sha256((p/f).read_bytes()).hexdigest()==hd

X=S.Symbol("X")
def integral(P):
    return sum(v/S.Integer(i+1) for (i,),v in S.Poly(P,X).terms())

signed_clock_witness=list(map(F,("-3/2","-7/5","1/6","1/2","7/4","2","9/4","11/4")))
old_bad=list(map(F,("5/7","-5/7")))
for live_count in range(1,6):
    V=signed_clock_witness[:live_count]
    N=prod(X-R for R in V)
    assert S.Poly(N,X).degree()<=5 and all(N.subs(X,R)==0 for R in V)
    assert all(N.subs(X,R)!=0 for R in old_bad)
    A=S.Matrix([[R**j for R in V]for j in range(live_count)])
    assert A.det()==prod(b-a for a,b in combinations(V,2))
# Check product-annihilation precisely at d=3,4 and not at d=4,j=1.
assert [(d,j) for d in range(3,9) for j in (0,1) if d<=4-j]==[(3,0),(3,1),(4,0)]
for d,j in ((3,0),(3,1),(4,0)):
    V=signed_clock_witness[:d]
    A=S.Matrix([[R**k for R in V] for k in range(d)])
    assert A.det()==prod(b-a for a,b in combinations(V,2)) and not A.nullspace()
print("all pure tests with at most five live rows; original dead-product ranks: (3,0),(3,1),(4,0)")
for count in range(6):
    V=signed_clock_witness[:count]
    P=prod((X-R)**2 for R in V)
    assert S.Poly(P,X).degree()==2*count<=10 and integral(P)>0
    assert all(P.subs(X,R)==0 for R in V)
V=signed_clock_witness[:5]
for t,endpoint in ((X,0),(1-X,1)):
    P=t*prod((X-R)**2 for R in V)
    assert S.Poly(P,X).degree()==11 and integral(P)>0
    assert all(P.subs(X,R)==0 for R in V+[endpoint])
print("signed exterior support controls: square through degree ten and both anchored degree-eleven tests")
H=S.Matrix([[integral(X**(i+j+1)*(1-X))for j in range(5)]for i in range(5)])
M=S.Matrix([-integral(X**(i+6)*(1-X)) for i in range(5)])
assert all(H[:i,:i].det()>0 for i in range(1,6))
p=X**5+sum(v*X**i for i,v in enumerate(H.inv()*M))
assert S.expand(132*p)==132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
print("unique monic degree-five Lobatto nodal polynomial from the actual endpoint moments")
p=locate("erk12-f11-dense-six-tight-suffix-cap")
head=locate("erk12-f11-real-dense-six-three-contacts")
log=check_output([executable,"-B",str(p/"lobatto.py")],
                 env={**environ,"F11_FORWARD_DIR":str(head)})
assert log==(p/"lobatto.log").read_bytes()
print(log.decode(),end="")
