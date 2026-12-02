"""True first-clock recurrence: all characteristic-four residue fibres."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
import sys

from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_poly

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-fixed-literal-nonzero-square-second-fourteen-off-fixed" / "replay.py")
spec = spec_from_file_location("off_fixed", source)
R = module_from_spec(spec)
spec.loader.exec_module(R)
A = R.A


def check(prime, expected):
    roots, cards, f, _ = A.fixed(prime)
    Fp = A.derivative(A.F)
    omega = {a: A.ev(A.J(cards[a]),1) for a in roots}
    extra = []
    for x,y in permutations(roots,2):
        sites = [a for a in roots if a!=x]
        K = {}
        for a in sites:
            J1 = A.J(A.divlin(A.F,a))
            K[a] = A.unit(A.ev(J1,y)/f[y]-A.ev(J1,x)/f[x],prime)
        cols = []
        for r in sites:
            P = A.interp(sites,[Q(int(a==r),r*K[r]) for a in sites],prime)
            H = [0,0]+A.mul_lin(P,x)
            J1 = A.J(H)
            cols.append([A.md(K[a]*(A.ev(J1,a)-f[a]*A.ev(J1,x)/f[x])
                              /(a*(a-x)),prime) for a in sites])
        X = nmod_poly([0,1],prime)
        def c(t):
            return nmod_poly([t],prime)
        M = [[c(cols[j][i]*pow(a-x,-1,prime))-(X if i==j else c(0))
              for j in range(4)] for i,a in enumerate(sites)]
        E = R.det4(M)
        assert E.degree()==4 and E.leading_coefficient()==1
        for u,v in permutations([a for a in sites if a!=y],2):
            gc = omega[u]*(1-u)**2*(Q(1-u,1-v)-Q(3,2))
            gd = -omega[v]*(1-v)**2/2
            norms = 1
            for P,_ in E.factor()[1]:
                deg = P.degree()
                if deg==1:
                    field = fq_default_ctx(prime,1,"r")
                    t = field(-int(P[0])*pow(int(P[1]),-1,prime))
                else:
                    fp = fmpz_mod_poly_ctx(prime)([int(a) for a in P.coeffs()])
                    field = fq_default_ctx(modulus=fp,var="r")
                    t = field.gen()
                ev = lambda a: sum(field(int(b))*t**j for j,b in enumerate(a.coeffs()))
                I = R.kernel1([[ev(a) for a in row] for row in M])
                assert I is not None
                zu = A.md(gc*A.ev(Fp,u)*(u-x)/K[u],prime)*I[sites.index(u)]
                zv = A.md(gd*A.ev(Fp,v)*(v-x)/K[v],prime)*I[sites.index(v)]
                L = [A.md(K[a]*f[a]/A.ev(Fp,a),prime)*
                     (A.md(Q(a-v,u-v),prime)*zu+A.md(Q(u-a,u-v),prime)*zv)
                     for a in sites]
                sold = sum(a*prod(I[j] for j in range(4) if j!=i)
                           for i,a in enumerate(L))
                assert sold!=0
                norm = (sold**((prime**deg-1)//(prime-1))).to_list()
                assert norm[0] and all(t==0 for t in norm[1:])
                norms = norms*int(norm[0])%prime
            extra.append(norms)
    got=prod(extra)%prime
    assert len(extra)==120 and got==expected
    print(f"120 actual repeated-first-clock eigenline gates: {got} mod {prime}")


if __name__ == "__main__":
    for p,expected in ((181,70),(479,89),(1013,869),(1549,900)):
        check(p,expected)
