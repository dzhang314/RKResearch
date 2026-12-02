"""The fixed compensated-cardinal cubics for two actual strict raw factors."""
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
    j={a:A.J(A.divlin(A.F,a)) for a in roots}
    leaders,rs=[],[]
    for x,theta in permutations(roots,2):
        sites=[a for a in roots if a!=x]
        jt=A.J(card[theta])
        V={a:A.unit(A.ev(jt,a)-f[a]*A.ev(jt,x)/f[x],prime) for a in sites}
        def C(k,a):
            return V[a]*(A.ev(j[a],k)/f[k]-A.ev(j[a],x)/f[x])/A.unit(a*(a-x),prime)
        for a,b in permutations(sites,2):
            if theta not in (a,b):
                continue
            ca=A.interp(sites,[C(a,z) for z in sites],prime)
            lb=Q(b-x,A.unit(a-x,prime))*A.unit(ca[3],prime)
            others=[z for z in sites if z!=a]
            cb=A.interp(others,[C(b,z)-lb*z**3 for z in others],prime)+[lb]
            leaders.append(A.md(ca[3],prime))
            rs.append(A.res_cubic(ca,cb,prime))
    assert len(rs)==120 and all(rs)
    assert (prod(leaders)%prime,prod(rs)%prime)==expected
    print(f"120 compensated cubic leaders and original strict contacts: {expected} mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for p,expected in ((479,(130,192)),(1013,(288,352)),(1549,(1294,103))):
        check(p,expected)
