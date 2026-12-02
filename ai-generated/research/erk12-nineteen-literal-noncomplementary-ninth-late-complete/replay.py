"""Genuine physical old7 quartic primitive in both forced raw6 fibres."""
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-literal-noncomplementary-ninth-late-clocks"/"replay.py")
spec=spec_from_file_location("literal_raw_clocks",source)
R=module_from_spec(spec)
spec.loader.exec_module(R)
A=R.A


def gate(x,theta,prime):
    poly,X,H,p,t,q,D,N=R.data(x,theta,prime)
    def con(a):
        return poly([a])
    def inv(r):
        g,u,_=r.xgcd(q)
        assert g.degree()==0
        return (u*pow(int(g[0]),-1,prime))%q
    def ev(f,r):
        a=con(0)
        for b in reversed(f):
            a=(a*r+con(b))%q
        return a
    Y=(N*inv(D))%q
    T,P=con(t),con(p)
    vt=con(A.unit(A.ev(H,t),prime))
    V6=(ev(H,X)*inv(vt))%q
    V7=(ev(H,Y)*inv(vt))%q
    W=A.J([0,0,*A.mul_lin(A.mul_lin([1],t),p)])
    def m0(z,v):
        return (z*z*inv(T)*(z*con(Q(1,3))-T)
                +(con(Q(8,3)*t*t)-con(2*t)*z)*v)%q
    M6=m0(X,V6)
    B=(Y*Y*(Y-P)**2+(Y-P)*con(t**3)*V7)%q
    M7=(m0(Y,V7)-(X-T)*con(1/(4*t**3))*B)%q
    beta=con(A.ev(W,p)/(Q(4,3)*t*t))
    vals=[-con(A.ev(W,t)),con(A.ev(W,p)),-(ev(W,X)+beta*M6)*inv(V6)]
    nodes=[T,P,X]
    T2=sum(v*prod((Y-w)*inv(z-w)%q for k,w in enumerate(nodes) if i!=k)%q
           for i,(z,v) in enumerate(zip(nodes,vals)))%q
    g=(ev(W,Y)+V7*T2+beta*M7-X*B*con(Q(1,4)))%q
    return int(q.leading_coefficient()),R.norm(g,q,prime)


def check(prime,expected):
    rr=[gate(x,theta,prime) for x,theta in permutations(A.split(prime),2)]
    assert len(rr)==20 and all(all(row) for row in rr)
    assert tuple(prod(a)%prime for a in zip(*rr))==expected
    print(f"20 exact actual seventh-row quadratic-fibre gates: {expected} mod {prime}")


if __name__=="__main__":
    for p,expected in ((479,(368,370)),(1013,(198,744)),(1549,(759,858))):
        check(p,expected)
