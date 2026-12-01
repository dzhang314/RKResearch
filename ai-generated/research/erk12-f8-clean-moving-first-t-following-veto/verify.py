"""Actual next-original-reader determinant at the certified exterior t fibre."""
from pathlib import Path
from hashlib import sha256
from functools import reduce
from math import prod
import os,sys
from flint import arb
base=Path(os.environ.get("RK_FIRST_T_PACKET",str(Path(__file__).resolve().parent.parent/"erk12-f8-clean-moving-first-t-root")))
assert sha256((base/"kernel.py").read_bytes()).hexdigest()=="8ab4a3c55f34422d45a49fef4d4ce074dc153470a13ca503ca6c92250fc42441"
assert sha256((base/"verify.py").read_bytes()).hexdigest()=="dbcec440eb05d8b57b7a3d731bf6b823467895d210fcc28a8a60125e2d6ff5ff"
# Execute the pinned whole actual first-t guard, then import its verified fields.
sys.path.insert(0,str(base))
from physical import aQ,box,di,Pi,R,A,shape,cf,s,u,o,z
from verify import pm,ev
tau,t,g,k,beta,Ts,Tu=shape
G=lambda x:x**3-x
D=lambda x:x*(x-1)
I=lambda x:x**3/3-x*x/2
J=lambda P,x:x*ev([c/(i+1)for i,c in enumerate(P)],x)
Y=[o,s,u]
c0=di[0]+o/6
c1=-(Pi[0]-o/4)
assert 0 not in c0
qc=D(s)*G(u)-D(u)*G(s)
assert 0 not in qc
gauss=lambda a,b:((a*G(u)-b*D(u))/qc,(D(s)*b-G(s)*a)/qc)
slope=gauss(-D(t),-G(t))
dt=di[0]*cf[0]*(tau-t)/(cf[3]*(tau-1))
Pt=(Pi[0]*cf[0]*(s-t)+Pi[1]*cf[1]*(t-1))/(cf[3]*(s-1))
phi=[c0*P+c1*d for P,d in zip(Pi,di)]+[c0*Pt+c1*dt]
assert 0 not in phi[0] or 0 not in phi[3]
B1=[z,z,t,-(1+t),o]
f0=[z,(phi[0]*t-phi[3]/t)/(t-1),(phi[3]/t-phi[0])/(t-1)]
def read(P,S,U):
    vals=[-J(P,1)+g*S+k*U,-J(P,s),-J(P,u)+beta*S]
    return P,S,U,vals
tests=[read(B1,ev(B1,s),ev(B1,u)),read(f0,ev(f0,s)-phi[1],ev(f0,u)-phi[2])]
signs=[]
for i,w0 in enumerate(R):
    w=w0*tau
    nodes=A+[r for j,r in enumerate(R)if j!=i]
    poly=reduce(pm,([-r,o]for r in nodes),[o])
    co=J(poly,o)
    assert 0 not in co
    nw=di[0]*cf[0]*(tau-w)/(co*(tau-1))
    pw=(Pi[0]*cf[0]*(s-w)+Pi[1]*cf[1]*(w-1))/(co*(s-1))
    g0=gauss(I(w)-nw,w**4/4-w*w/2+pw)
    ls=[prod((w-y)/(x-y)for j,y in enumerate(Y)if i!=j)for i,x in enumerate(Y)]
    G0=[];G1=[]
    for P,S,U,base in tests:
        G0.append(co*(-J(P,w)+g0[0]*S+g0[1]*U)-sum(a*b*c for a,b,c in zip(cf,ls,base)))
        G1.append(co*(slope[0]*S+slope[1]*U))
    det=G0[0]*G1[1]-G0[1]*G1[0]
    assert 0 not in det
    sign=1 if det>0 else -1
    signs.append(sign)
    print("actual prior-t tap compatibility determinant at free node",i+1,"sign",sign)
print("all four next-node real possibilities fail the original simultaneous two-read condition",signs)
