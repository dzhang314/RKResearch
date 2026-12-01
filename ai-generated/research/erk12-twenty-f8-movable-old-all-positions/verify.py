"""Exact contact compression and interval high-column masks for all 24 placements."""
import sys
import runpy
from argparse import ArgumentParser
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from functools import reduce
import sympy as S
from flint import arb

T,z,w,s=S.symbols("T z w s")
q0,q1,q2=S.symbols("q0 q1 q2")
D=15*(T-2)**2
N=12*T*T-45*T+40
C=T*N-2*D
W=3*T*T*N*N-15*T*N*D+20*D*D
a=N/D; b=2/T; v=T*a
omega=v**3*(3*v*v-15*v+20)/16
P=lambda x:x*(x-1)*(x-s)
L=[P(a)*a**i-omega*P(b)*b**i for i in range(3)]
assert S.cancel(L[2]-(a+b)*L[1]+a*b*L[0])==0
rec=T*D*q2-(T*N+2*D)*q1+2*N*q0
assert S.cancel(D*T*(q2-(a+b)*q1+a*b*q0)-rec)==0 and S.degree(rec,T)==3
expr=(q1-a*q0)*P(a)-omega*(q1-b*q0)*P(b)
num=120*T*(T-2)*(q1*D-q0*N)*(N-D)*(N-s*D)+N*N*W*(q1*T-2*q0)*(2-s*T)
assert S.cancel(expr*8*T*D**5/(N*(T-2))-num)==0
ratio,rem=S.div(num,C,T)
assert rem==0 and S.degree(ratio,T)==9
print("Exact two-atom contact compression: cubic recurrence and ninth-degree ratio after guarded factors")

cl=ArgumentParser()
cl.add_argument("--ingress",type=Path,default=Path(__file__).resolve().parents[1]/"erk12-twenty-f8-movable-old-ingress/verify.py")
cl.add_argument("--old",type=Path,default=Path(__file__).resolve().parents[1]/"erk12-twenty-one-real/build21.py")
a0=cl.parse_args()
assert sha256(a0.ingress.read_bytes()).hexdigest()=="a13ddea99761d6d6f29a5a7ab86a9b07fd1c23d28cc4477f544e7c67bd7dac58"
# Replay prior exact scalar fibre and exact literal order11 first.
saved=sys.argv[:]
sys.argv=[str(a0.ingress),"--old",str(a0.old)]
try:
    E=runpy.run_path(str(a0.ingress))
finally:
    sys.argv=saved
ar,os,k,dlt=(E[h]for h in ("realr","other","kk","Delta"))
Z,O,nod,I,G=(E[h]for h in ("az","ao","nodA","IA","gi"))
rr=O-ar
xs=[O-y for y in os]+[rr]
assert abs(k)>arb(6) and abs(dlt)>arb("0.007")
g=arb("1/132")
tests=[[] for _ in range(4)]
for se in permutations(range(4)):
    _,iq,ip,is_=se
    q,p,s=(xs[i]for i in (iq,ip,is_))
    xi=(lambda h:(I(h,O)+k*I(h,s))/dlt) if is_==3 else (lambda h:I(h,s)/(s*G(s)))
    eta=lambda h:(I(h,O)-g*xi(h))/k
    def read(h,x,j):
        w=I(h,x)+(eta(h) if j==3 else Z)
        return w/(x*G(x))-xi(h)
    h0=nod([Z,O,p,s]); h1=[Z]+h0
    result=read(h0,p,ip)*read(h1,q,iq)-read(h1,p,ip)*read(h0,q,iq)
    assert result.is_finite()
    tests[se.index(3)].append(result)
bounds=(34,468,4981,118)
assert all(len(v)==6 and all(abs(e)>arb(b)for e in v)for b,v in zip(bounds,tests))
print("Exact P24 fibre: four physical r positions covered, six orders each; lower bounds",bounds)
