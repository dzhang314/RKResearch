"""Exact homogeneous quartics for the literal silent first-at-twelve tap."""
from importlib.util import module_from_spec, spec_from_file_location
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


def gate(z,roots,prime):
    sites = [a for a in roots if a!=z]
    f=A.J(A.F)
    fs={a:A.unit(A.ev(f,a),prime) for a in roots}
    fp={a:A.unit(A.ev(A.derivative(A.F),a),prime) for a in sites}
    gp={a:A.unit(prod(a-b for b in sites if b!=a),prime) for a in sites}
    ups={a:A.unit((a-z)*a*fp[a],prime) for a in sites}
    def poly(values):
        return nmod_poly([A.md(a,prime) for a in values],prime)
    # Homogeneous coordinates (L0,L1); take L0=1 and keep degree-four padding.
    l={a:poly([1,a]) for a in sites}
    h={a:A.J(A.divlin(A.F,a)) for a in sites}
    pe={a:{s:(A.ev(h[a],s)-fs[s]*A.ev(h[a],z)/fs[z])/fp[a]
            for s in sites} for a in sites}
    T={s:sum(poly([ups[a]*pe[a][s]])*prod(l[b] for b in sites if b!=a)
             for a in sites) for s in sites}
    v={a:l[a]*T[a]*poly([1/(gp[a]*ups[a])]) for a in sites}
    a,b=sum(v.values()),sum(s*v[s] for s in sites)
    assert max(a.degree(),b.degree())<=4
    pp=[[int(a[j]) for j in range(5)],[int(b[j]) for j in range(5)]]
    return A.det([[0]*i+x+[0]*(3-i) for x in pp for i in range(4)],prime)


def check(prime,expected):
    roots=A.split(prime)
    ds=[gate(z,roots,prime) for z in roots]
    assert len(ds)==5 and all(ds) and prod(ds)%prime==expected
    print(f"5 homogeneous quartic resultants: {expected} mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for prime,expected in ((181,128),(479,44),(1013,852),(1549,540)):
        check(prime,expected)
