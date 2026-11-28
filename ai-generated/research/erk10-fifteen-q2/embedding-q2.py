#!/usr/bin/env python3
"""Selected literal tower homomorphism over Q2 with certified dyadic balls."""
from pathlib import Path
from fractions import Fraction as F
from math import lcm,gcd
from importlib.util import spec_from_file_location,module_from_spec
import json,sys
sp=spec_from_file_location("head_q2",Path(__file__).with_name("head-q2.py"))
Q=module_from_spec(sp);sp.loader.exec_module(Q)
def integral(cs):
    D=lcm(*(x.denominator for x in cs))
    v=[int(x*D)for x in cs]
    d=abs(gcd(*v));return [x//d for x in v]
def verify(data):
    U=list(map(F,data["relations"]["R"]))
    assert U[-1]==1
    J=integral(U)
    assert J in [[115648,-792930,1561391,-925590],[-115648,792930,-1561391,925590]]
    gr=Q.roots(J,90)
    (R,rt),(g,gt),(h,ht)=gr
    assert (rt,gt,ht)==((0,0),(0,1),("inf",0))
    assert all(x.finite() for x in (R-g,R-h,g-h))
    G=[list(map(F,row))for row in data["relations"]["g"]]
    assert G==[[U[1],U[2],1],[U[2],1,0],[1,0,0]]
    def eval_gR(f):return Q.ev([Q.ev(list(map(F,y)),R)for y in f],g)
    A=[eval_gR(f)for f in data["relations"]["a"]]
    assert data["relations"]["a"][-1]==[['1','0','0'],['0','0','0']]
    d=A[1]*A[1]-4*A[0]
    assert d.vt()==(0,1)
    c=(d-1)/8; assert c.p>=3
    M=2**c.p
    center=F(c.m);assert center.denominator==1
    p=[(-int(center))%M,1,2]
    initial=int(center)%2
    sq=1+4*Q.lift(p,initial,c.p)
    # s=1+4u for u+2u²=(d−1)/8; a second square root is −s.
    a=(sq-A[1])/2
    b=(-sq-A[1])/2
    assert (a-b).vt()==(0,1) or (a-b).vt()==(0,5)
    E=Q.ev([eval_gR(f)for f in data["normalized_order11_bush_defect"]],a)
    assert E.vt() is not None
    print("dyadic images R,g,h",[(x.vt(),t)for x,t in gr])
    print("actual head discriminant",d.vt(),"precision",d.p,"a,b",[x.vt()for x in (a,b)])
    print("bush residual in chosen Q2 homomorphism",E.vt(),"precision",E.p)
    print("Q2 homomorphism from all three actual monic relations")
if __name__=="__main__":
    verify(json.loads(Path(sys.argv[2]).read_text()))
