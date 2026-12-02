"""Two homogeneous binary cubics for the literal 11/12 chronology."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
from flint import nmod_poly
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
A = module_from_spec(spec)
spec.loader.exec_module(A)


def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in m[1:]])
               for i,x in enumerate(m[0]))


def gates(z, y, roots, prime):
    f = A.J(A.F)
    fs = {a:A.unit(A.ev(f,a),prime) for a in roots}
    sites = [a for a in roots if a not in (z,y)]
    models = [[0]*(i+2)+[z*y,-z-y,1] for i in range(3)]
    h = [[A.ev(b,a)-fs[a]*A.ev(b,z)/fs[z] for b in map(A.J,models)]
         for a in [y]+sites]
    pivot = next(i for i in reversed(range(3)) if A.md(h[0][i],prime))
    basis = []
    for i in range(3):
        if i != pivot:
            v = [0]*3
            v[i] = h[0][pivot]
            v[pivot] = -h[0][i]
            basis.append(v)
    def poly(v):
        return nmod_poly([A.md(sum(t*x for t,x in zip(b,v)),prime)
                          for b in basis],prime)
    u = [poly([A.ev(b,a) for b in models]) for a in sites]
    r = [poly([(a-z)*(a-y)*A.ev(A.derivative(b),a) for b in models])
         for a in sites]
    v = [poly(x) for x in h[1:]]
    a = det([[w,x*w,k] for x,w,k in zip(sites,u,v)])
    b = det([[w,x*w,k] for x,w,k in zip(sites,u,r)])
    assert max(a.degree(),b.degree()) <= 3
    ap, bp = [int(a[i]) for i in range(4)], [int(b[i]) for i in range(4)]
    return A.det([[0]*i+v+[0]*(2-i) for v in (ap,bp) for i in range(3)],prime)


def check(prime, expected):
    roots = A.split(prime)
    rs = [gates(z,y,roots,prime) for z,y in permutations(roots,2)]
    assert len(rs)==20 and all(rs) and prod(rs)%prime==expected
    print(f"20 homogeneous cubic Sylvester gates: {expected} mod {prime}")


if __name__ == "__main__":
    A.SPLITS[1013] = (347,468,507,546,667)
    A.SPLITS[1549] = (238,392,775,1158,1312)
    for prime, expected in ((181,111),(479,284),(1013,172),(1549,1410)):
        check(prime,expected)
