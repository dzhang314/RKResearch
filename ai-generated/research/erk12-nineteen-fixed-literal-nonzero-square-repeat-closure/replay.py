"""Exact fixed Möbius and genuine reflected pure checks for the overlap."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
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
    roots,cards,f,_=A.fixed(p)
    Dp=A.derivative(A.D)
    omega={a:A.ev(A.J(cards[a]),1) for a in roots}
    fit, reflected=[],[]
    for x in roots:
        other=[a for a in roots if a!=x]
        J1=A.J(cards[x])
        U={a:A.ev(J1,a)/f[a] for a in other}
        v=A.det([[1,a,U[a],a*U[a]] for a in other],p)
        assert v
        fit.append(v)

        h=A.J(A.divlin(A.F,x))
        H={a:A.unit(A.ev(h,a),p) for a in roots}
        S={a:Q(1,A.unit(A.ev(Dp,a)*H[a],p)) for a in roots}
        for c,d in permutations(other,2):
            gc=omega[c]*(1-c)**2*(Q(1-c,1-d)-Q(3,2))
            gd=-omega[d]*(1-d)**2/2
            g=lambda a:S[a]*((a-d)*gc/S[c]+(c-a)*gd/S[d])/(c-d)
            e=A.md(sum(g(a)*f[a]*(a-x) for a in roots),p)
            assert e
            reflected.append(e)
    got=(prod(fit)%p,prod(reflected)%p)
    assert len(fit)==5 and len(reflected)==60 and got==expected
    print(f"5 fixed affine-ratio + 60 true last-two gates: {got} mod {p}")


if __name__=="__main__":
    for p,expected in ((181,(164,154)),(479,(408,170)),
                       (1013,(196,160)),(1549,(459,1379))):
        check(p,expected)
