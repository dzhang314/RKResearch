"""The true compensated cardinal is not an affine honest profile."""
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
A = module_from_spec(spec)
spec.loader.exec_module(A)
A.SPLITS.update({1013: (347,468,507,546,667),
                 1549: (238,392,775,1158,1312)})


def check(p,expected):
    roots,cards,_,_ = A.fixed(p)
    Dp = A.derivative(A.D)
    got = []
    for k in (0,1):
        H = {a:A.unit(a*a*A.ev(Dp,a)*(a-1)**k,p) for a in roots}
        coeff = []
        for r in roots:
            J1 = A.J(cards[r])
            u = A.interp(roots,[A.ev(J1,a)/H[a] for a in roots],p)
            v = A.md(u[4],p)
            assert v
            coeff.append(v)
        got.append(prod(coeff)%p)
    assert tuple(got)==expected
    print(f"5 compensated fixed-clock gates each for both honest profiles: {got} mod {p}")


if __name__=="__main__":
    for p,expected in ((181,(145,157)),(479,(427,152)),
                       (1013,(907,140)),(1549,(68,769))):
        check(p,expected)
