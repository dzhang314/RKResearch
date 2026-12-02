"""Two exact cubics in the last first-honest-at-eleven chronology."""
from fractions import Fraction as Q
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


def gates(z,c,d,roots,prime):
    sites = [a for a in roots if a != z]
    r,t = [a for a in sites if a not in (c,d)]
    f = A.J(A.F)
    fs = {a:A.unit(A.ev(f,a),prime) for a in roots}
    dp = {a:A.unit(prod(a-b for b in sites if b!=a),prime) for a in sites}
    hull = A.mul_lin(A.F,1)
    weights = {a:A.ev(A.J(A.divlin(hull,a)),1)/
                 A.unit(A.ev(A.derivative(hull),a),prime) for a in (c,d)}
    yc,yd = 1-c,1-d
    Gc = A.unit(weights[c]*yc*yc*(Q(yc,yd)-Q(3,2)),prime)
    Gd = A.unit(-weights[d]*yd*yd/2,prime)
    uc = A.unit(Gd*dp[d]/(Gc*dp[c]),prime)
    beta = {a:A.unit(fs[a]*(a-z)/dp[a],prime) for a in sites}
    def poly(v):
        return nmod_poly([A.md(a,prime) for a in v],prime)
    x = poly([0,1])
    D0, N = poly([beta[r],beta[c]/uc+beta[d]]), poly([0,-beta[t]])
    u = {r:x*D0,t:N,c:poly([uc])*D0,d:D0}
    j = {a:A.J([0,0,*A.mul_lin(A.interp(sites,[int(s==a) for s in sites],prime),z)])
         for a in sites}
    anchor = {a:A.unit(a*a*(a-z),prime) for a in sites}
    H = {s:sum(poly([(A.ev(j[a],s)-fs[s]*A.ev(j[a],z)/fs[z])/anchor[a]])*u[a]
               for a in sites) for s in sites}
    def L(a):
        return poly([Q(a-d,(c-d)*uc)])*H[c]+poly([Q(a-c,d-c)])*H[d]
    g0,g1 = H[r]-x*L(r),D0*H[t]-N*L(t)
    assert max(g0.degree(),g1.degree())<=3
    g0,g1 = [int(g0[i]) for i in range(4)], [int(g1[i]) for i in range(4)]
    return A.det([[0]*i+p+[0]*(2-i) for p in (g0,g1) for i in range(3)],prime)


def check(prime,expected):
    roots = A.split(prime)
    rs = [gates(z,c,d,roots,prime) for z,c,d in permutations(roots,3)]
    assert len(rs)==60 and all(rs) and prod(rs)%prime==expected
    print(f"60 exact last-at-eleven Sylvester gates: {expected} mod {prime}")


if __name__ == "__main__":
    A.SPLITS[1013] = (347,468,507,546,667)
    for prime, expected in ((181,117),(479,231),(1013,497)):
        check(prime,expected)
