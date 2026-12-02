"""Exact deficient-rank first9 late-miss scalar gate."""
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-quiet-complementary-packed-donors"/"replay.py")
spec=spec_from_file_location("packed_donors",source)
A=module_from_spec(spec)
spec.loader.exec_module(A)


def check(prime,expected):
    vals=[]
    for x,theta in permutations(A.split(prime),2):
        H=A.divlin(A.divlin(A.D,x),theta)
        p=A.ev(A.J([0,0,*H]),x)/A.unit(A.ev(A.J([0,*H]),x),prime)
        r=p/x
        t=r/2
        I=[Q(1,j+3)-r*Q(1,j+2) for j in range(4)]
        q=[I[1]*I[3]-I[2]**2,I[1]*I[2]-I[0]*I[3],I[0]*I[2]-I[1]**2]
        D=t*t*q[2]+A.ev(q,t)
        N=t*q[0]
        v=(t*A.ev(q,t)*sum(h*x**j*N**j*D**(3-j) for j,h in enumerate(H))
           -A.ev(H,x*t)*N*sum(a*N**j*D**(2-j) for j,a in enumerate(q)))
        vals.append(A.md(A.unit(v,prime),prime))
    assert len(vals)==20 and prod(vals)%prime==expected
    print(f"20 fixed deficient first9 late-missed gates: {expected} mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for p,expected in ((479,273),(1013,106),(1549,49)):
        check(p,expected)
