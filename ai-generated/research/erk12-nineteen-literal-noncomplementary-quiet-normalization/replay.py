"""Fixed p guards for an actual late miss in the noncomplementary literal chart."""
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
    roots=A.split(prime)
    out=[]
    for x,theta in permutations(roots,2):
        H=A.divlin(A.divlin(A.D,x),theta)
        denominator=A.unit(A.ev(A.J([0,*H]),x),prime)
        numerator=A.unit(A.ev(A.J([0,0,*H]),x),prime)
        p=numerator/denominator
        matched=A.unit(A.ev(H,p)+4*A.ev(H,p/2),prime)
        out.append([A.md(v,prime) for v in (denominator,numerator,matched,A.unit(p-1,prime))])
    assert len(out)==20 and tuple(prod(c)%prime for c in zip(*out))==expected
    print(f"20 fixed late-miss primitive and matched-old4 gates: {expected} mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    check(479,(350,79,263,208))
    check(1013,(651,675,261,769))
