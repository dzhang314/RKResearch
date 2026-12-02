"""First-at-nine noncomplementary constant matched-old4 square contact."""
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from flint import nmod_poly
import sys

sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-quiet-complementary-packed-donors"/"replay.py")
spec=spec_from_file_location("packed_donors",source)
A=module_from_spec(spec)
spec.loader.exec_module(A)


def check(prime):
    def poly(v):
        return nmod_poly([A.md(x,prime) for x in v],prime)
    r=poly([0,1])
    t=poly([Q(1,2)])*r
    I=[poly([Q(1,j+3),-Q(1,j+2)]) for j in range(4)]
    q0,q1,q2=I[1]*I[3]-I[2]**2,I[1]*I[2]-I[0]*I[3],I[0]*I[2]-I[1]**2
    assert q0.gcd(q1).degree()==0
    D=t*t*q2+q0+q1*t+q2*t*t
    N=t*q0
    for x in A.split(prime):
        G=A.divlin(A.D,x)
        gr=sum(poly([g*x**j])*r**j for j,g in enumerate(G))
        gt=sum(poly([g*x**j])*t**j for j,g in enumerate(G))
        P=gr+4*gt
        S=sum(poly([g*x**j])*N**j*D**(4-j) for j,g in enumerate(G))+gt*q0*q0*(q0-2*D)*D
        assert P.degree()==4 and S.degree()==16 and P.gcd(S).degree()==0
    print(f"5 literal calibrated constant-square coprimeness gates mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for p in (181,479,1013,1549):
        check(p)
