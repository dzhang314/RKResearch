"""Exact signed-cardinal cubic and both physical stage-twelve tests."""

from itertools import permutations
from math import prod
from pathlib import Path
import sys

support = 'erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-second-thirteen-complete'
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/support))
from exact_poly import marks, polynomials, quadratic, split_roots


def run(p, expected):
    P,inv,inverse,resultant = polynomials(p)
    roots = split_roots(p)
    gamma = P([0,1])
    delta = -1-gamma
    dig = [1]*4
    count = 0
    for fixed in permutations(roots,3):
        u,W,Z = fixed
        w,z = W*inv(u) % p,Z*inv(u) % p
        polys,integral,card = marks(w,z,p,inv)
        R,T = gamma*inv(w*w),delta*inv(z*z)
        values = [integral(c) for c in (1,w,z)]
        assert all(f[3] for f in values)
        q_w,b_z = polys(w)[1],polys(z)[2]
        assert q_w and b_z

        # In the scaled monomial primitive basis, find the three cardinal
        # coefficients of V at 1,w,z using its first three entries.
        vector = [(k+1)*((z-1)*(R*w**k-1)-(w-1)*(T*z**k-1))
                  for k in (1,2,3)]
        m0,m1,m2 = [sum(g*v for g,v in zip(
                         quadratic([card(x,c) for x in range(3)],inv(2)),vector))
                    for c in (1,w,z)]
        chi = ((w-1)**2*m0*m1*delta+(z-1)**2*m0*m2*gamma+(z-w)**2*m1*m2)
        d0 = m0*gamma*delta+m1*delta+m2*gamma
        d1 = m0*gamma*delta+w*m1*delta+z*m2*gamma
        assert chi.deg == 3
        guards = [gamma,delta,d0,d1-d0,d1-w*d0,d1-z*d0]
        gv = [resultant(chi,g % chi) for g in guards]
        assert all(gv)
        x = d1*inverse(d0,chi) % chi

        def fit(y,k):
            a,b,c = [v[k] for v in values]
            return (P(-a*card(y,1))-R*(b*card(y,w))-T*(c*card(y,z))) % chi

        i_z = inverse(T*b_z,chi)
        i_w = inverse(R*q_w,chi)
        q_z = polys(z)[1]

        def mixed(b0,b1,b2):
            tz = b2*i_z % chi
            tw = (b1-T*q_z*tz)*i_w % chi
            return ((x-1)*(b0-(R*w-1)*tw-(T*z-1)*tz)
                    -(w-1)*tw-(z-1)*tz) % chi

        checks = []
        for Y in roots:
            if Y in fixed:
                continue
            y = Y*inv(u) % p
            J = integral(y)
            rho = -fit(y,3)*inv(J[3]) % chi
            row = [rho*J[k]+fit(y,k) for k in range(3)]
            checks.append(resultant(chi,mixed(*row)))
        assert len(checks) == 2 and all(checks)

        def possible_head(y):
            f = [fit(y,k) for k in range(4)]
            return f[3],mixed(*f[:3])

        # Synthetic quotient by (y-x), in degree two with a padded zero
        # leader allowed. The true characteristic-zero remainder is zero
        # at the actual solution; verify it even in each whole residue ring.
        def quotient(values):
            f0,f1,f2 = quadratic(values,inv(2))
            assert not (f0+x*(f1+x*f2)) % chi
            return (f1+x*f2) % chi,f2 % chi

        (f0,f1),(e0,e1) = [quotient(v) for v in zip(*(possible_head(k) for k in range(3)))]
        res = resultant(chi,(f0*e1-f1*e0) % chi)
        assert res
        rec = [prod(gv),prod(checks),res,chi[3]]
        dig = [d*r % p for d,r in zip(dig,rec)]
        count += 1

    assert count == 60 and tuple(dig) == expected
    print(f"EXACT {p}: {count} ordered triples, 120 fixed second and 60 "
          f"two-head tests over every cubic root; {dig}")


run(1373,(1025,689,1086,673))
run(1489,(763,863,132,384))
