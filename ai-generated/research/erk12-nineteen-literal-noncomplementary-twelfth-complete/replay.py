"""Fixed last-missed rough cross products for the noncomplementary chart."""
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
    roots,card,f,_=A.fixed(prime)
    weights={a:A.ev(A.J(card[a]),1) for a in roots}
    values,contacts=[],[]
    for x,theta,c,d in permutations(roots,4):
        Gp=A.derivative(A.divlin(A.D,x))
        j=A.J(card[theta])
        h=lambda a:A.ev(j,a)-f[a]*A.ev(j,x)/f[x]
        vc,vd=A.unit(h(c),prime),A.unit(h(d),prime)
        yc,yd=1-c,1-d
        Gc=weights[c]*yc**2*(Q(yc,yd)-Q(3,2))
        Gd=-weights[d]*yd**2/2
        val=Gc*vc*A.ev(Gp,c)*(d-theta)-Gd*vd*A.ev(Gp,d)*(c-theta)
        values.append(A.md(vc*vd,prime))
        contacts.append(A.md(val,prime))
    assert len(contacts)==120 and all(contacts)
    assert (prod(values)%prime,prod(contacts)%prime)==expected
    print(f"120 actual latest-missed raw exclusions: {expected} mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for prime,expected in ((479,(35,227)),(1013,(571,629)),(1549,(1545,873))):
        check(prime,expected)
