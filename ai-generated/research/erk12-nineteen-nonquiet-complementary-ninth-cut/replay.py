"""Fixed first-positive-at-nine gates, with separate actual missed clock."""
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
R = module_from_spec(spec)
spec.loader.exec_module(R)


def add(*polys):
    values = [Q(0)]*max(map(len, polys))
    for poly in polys:
        for i, x in enumerate(poly):
            values[i] += x
    return values


def scale(c, p):
    return [c*x for x in p]


def mul(p, q):
    values = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            values[i+j] += a*b
    return values


def det3(a):
    return sum(a[0][j]*(a[1][(j+1)%3]*a[2][(j+2)%3]-
                        a[1][(j+2)%3]*a[2][(j+1)%3])
               for j in range(3))


def exact_divlin(poly, r):
    assert R.ev(poly,r) == 0
    return R.divlin(poly,r)


def check(prime, roots, expected):
    R.SPLITS[prime] = roots
    xs = R.split(prime)
    deficient,singular = [],[]
    for p,z in permutations(xs,2):
        t = Q(p,2)
        G = R.divlin(R.D,p)
        I = [Q(z**(j+3),j+3)-p*Q(z**(j+2),j+2) for j in range(4)]

        det = R.unit(I[1]**2-I[0]*I[2],prime)
        q = [(-I[1]*I[3]+I[2]**2)/det,
             (-I[2]*I[1]+I[3]*I[0])/det,Q(1)]
        qt = R.unit(R.ev(q,t),prime)
        x = t*q[0]/R.unit(t*t+qt,prime)
        R.unit(x*(x-p)*(x-t),prime)
        V = scale(1/(t*qt),[0,*q])
        vx = R.unit(R.ev(V,x),prime)
        B = R.mul_lin(V,p)
        jb = R.J(B)
        beta = R.ev(jb,p)/(4*t*t/3)
        m0 = add([0,0,Q(-1),1/(3*t)],mul([Q(8,3)*t*t,-2*t],V))
        T = R.interp((t,p,x),(-R.ev(jb,t),R.ev(jb,p),
                              -(R.ev(jb,x)+beta*R.ev(m0,x))/vx),prime)
        m7 = add(m0,scale(-(x-t)/(4*t**3),
                         add([0,0,Q(p*p),Q(-2*p),1],
                             scale(t**3,R.mul_lin(V,p)))))
        K = add(jb,mul(V,T),scale(beta,m7))
        for r in (p,t,x):
            K = exact_divlin(K,r)
        S = add(G,scale(-1,mul(R.interp((t,x),(R.ev(G,t),
                                              R.ev(G,x)/vx),prime),V)))
        for r in (t,x):
            S = exact_divlin(S,r)
        val = R.det([S+[0],[0]+S,K+[0],[0]+K],prime)
        assert val
        deficient.append(val)

        jb8 = R.ev(R.J(R.divlin(R.F,z)),z)/R.unit(
            R.ev(R.derivative(R.F),z),prime)
        A = [[z**(j+1)*(z-p) for j in range(3)],I[:3],
             [I[j+1]-z*I[j] for j in range(3)]]
        da = R.unit(det3(A),prime)
        rhs = (1,jb8,0)
        q = [Q(det3([[rhs[r] if c==j else A[r][c]
                       for c in range(3)] for r in range(3)]),da)
             for j in range(3)]
        qt = R.unit(R.ev(q,t),prime)
        x = t*q[0]/R.unit(t*t*q[2]+qt,prime)
        R.unit(x*(x-p)*(x-t),prime)
        H = R.divlin(G,z)
        val = R.md(R.ev(H,x)*t*qt-R.ev(H,t)*x*R.ev(q,x),prime)
        assert val
        singular.append(val)
    assert len(deficient)==len(singular)==20
    assert (prod(deficient)%prime,prod(singular)%prime)==expected
    print(f"20 true deficient gates / 20 full missed gates {expected} mod {prime}")


if __name__ == "__main__":
    check(1013,(347,468,507,546,667),(273,997))
    check(1549,(238,392,775,1158,1312),(1165,808))
