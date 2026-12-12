#!/usr/bin/env python3
"""Fixed Lobatto third-proper-clock screen. Standard library only."""
from hashlib import sha256
from itertools import permutations
from math import comb
from pathlib import Path
import sys

P = 107
PINS = {
    "dirk14-width-twenty-low-nineteen-ranktwo-terminal-one-invariantize-affine-root":
        "d8d3fcbf69629b87f0de7fb153e5825d7ae9bfc93c22093e79b6dad3d2d9d5c3",
    "dirk14-width-twenty-low-nineteen-ranktwo-reflected-zero-second-root-clock-budget":
        "9cec74edcde995072fe200d42644cfae6f327371c4cdcfdd52f338c067e584ed",
    "dirk14-width-twenty-low-nineteen-ranktwo-lobatto-five-to-six-p107":
        "ba1e953c03bd0936fdd82902dc8a7b193a753e5a140f206e6846087ba55327db",
}

class K:
    # K = F_107[z]/(z^2-2), with coefficients in the displayed order.
    __slots__ = ("a", "b")
    def __init__(self, a=0, b=0):
        self.a, self.b = a % P, b % P
    @staticmethod
    def cast(x):
        return x if isinstance(x, K) else K(x)
    def __add__(self, x):
        x = K.cast(x)
        return K(self.a+x.a, self.b+x.b)
    __radd__ = __add__
    def __neg__(self):
        return K(-self.a, -self.b)
    def __sub__(self, x):
        return self + -K.cast(x)
    def __rsub__(self, x):
        return K.cast(x) + -self
    def __mul__(self, x):
        x = K.cast(x)
        return K(self.a*x.a+2*self.b*x.b, self.a*x.b+self.b*x.a)
    __rmul__ = __mul__
    def __eq__(self, x):
        x = K.cast(x)
        return (self.a, self.b) == (x.a, x.b)
    def __bool__(self):
        return self.a != 0 or self.b != 0
    def inv(self):
        n = (self.a*self.a-2*self.b*self.b) % P
        assert n, "nonunit"
        u = pow(n, -1, P)
        y = K(self.a*u, -self.b*u)
        assert self*y == 1
        return y
    def __truediv__(self, x):
        return self*K.cast(x).inv()
    def __rtruediv__(self, x):
        return K.cast(x)*self.inv()
    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        x, y = self, K(1)
        while k:
            if k & 1:
                y = y*x
            x = x*x
            k //= 2
        return y
    def pair(self):
        return (self.a, self.b)

def pmul(a, b):
    out = [K(0) for _ in range(len(a)+len(b)-1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = out[i+j]+x*y
    return out

def peval(p, x):
    return sum((a*x**i for i,a in enumerate(p)), K(0))

def primitive_value(p, x):
    return sum((a*x**(i+1)/(i+1) for i,a in enumerate(p)), K(0))

def linear_solve(a, b):
    # Direct small-field row reduction (independent of the moment Cramer forms).
    n = len(b)
    mat = [[K.cast(x) for x in row]+[K.cast(y)] for row,y in zip(a,b)]
    for j in range(n):
        i = next(i for i in range(j,n) if mat[i][j])
        mat[j], mat[i] = mat[i], mat[j]
        inv = mat[j][j].inv()
        mat[j] = [x*inv for x in mat[j]]
        for k in range(n):
            if k != j:
                s = mat[k][j]
                mat[k] = [x-s*y for x,y in zip(mat[k],mat[j])]
    out = [row[-1] for row in mat]
    assert all(sum((x*y for x,y in zip(row,out)),K(0)) == rhs for row,rhs in zip(a,b))
    return out

def roots_of_shifted_derivative():
    assert pow(2,(P-1)//2,P) == P-1
    L = [(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
    deriv = [K(j*L[j]) for j in range(1,8)]
    assert 7*L[7] == 24024 and deriv[-1] != 0
    roots = [K(23),K(24),K(84),K(85),K(54,9),K(54,-9)]
    assert len({x.pair() for x in roots}) == 6
    assert all(x not in (K(0),K(1)) for x in roots)
    fac = [deriv[-1]]
    for x in roots:
        fac = pmul(fac,[-x,K(1)])
        assert peval(deriv,x) == 0
    assert fac == deriv
    assert {(1-x).pair() for x in roots} == {x.pair() for x in roots}
    return roots

def triple_polynomials(t, z):
    D, E = 2*t-1, 2-t
    G = -t*t+4*t-1

    # Closed eliminated coefficients of the linear equation L*q=J.
    L = (-4*t*t+13*t-4)*z-t*(t+1)
    J = z**3*(3*z*z-5*(1+t)*z+10*t)/6
    points = (K(1),t,z)

    def moments(q):
        g = E*q
        return (z*z/2,z**3/3+g,z**4/4+3*g/2)

    def f_closed(q):
        m1,m2,m3 = moments(q)
        w = []
        for j,s in enumerate(points):
            x,y = [p for i,p in enumerate(points) if i != j]
            w.append((m3-(x+y)*m2+x*y*m1)/(s*(s-x)*(s-y)))
        return D*w[0]/6+t**3*E*w[1]/6+D*E*q*w[2]-D*E*q/2-(z-1)*G*q/2

    # Independent route: integrate the prefix hulls, and obtain the cleared
    # affine U_0 from the first- and second-row linear systems.
    f3 = pmul(pmul([K(0),K(1)],[-K(1),K(1)]),[-t,K(1)])
    yf3 = [K(0)]+f3
    ke_1 = -6*E*primitive_value(yf3,K(1))
    ke_t = -6*D*primitive_value(yf3,t)/t**3
    ke_z = ke_1+(ke_t-ke_1)*(z-1)/(t-1)
    f4 = pmul(f3,[-z,K(1)])
    l_direct = 10*(ke_z-E*z*(K(1)/2-t))
    j_direct = -10*primitive_value(f4,z)
    assert l_direct == L and j_direct == J

    dw1,dwt = linear_solve(
        [[K(1),t],[K(1),t*t]],
        [D*t*t/2,D*t**3/3+t**3*E/6],
    )
    u_1 = D*E/2
    u_t = E*dwt+D*dw1/t**3
    u_z = u_1+(u_t-u_1)*(z-1)/(t-1)
    assert u_z == D*E/2+(z-1)*G/2

    def f_direct(q):
        w = linear_solve([[s**i for s in points] for i in (1,2,3)],moments(q))
        return D*w[0]/6+t**3*E*w[1]/6+D*E*q*w[2]-u_z*q

    ys = []
    for q in (K(0),K(1),K(-1),K(2)):
        yc = f_closed(q)
        assert f_direct(q) == yc
        ys.append(yc)
    f0, yp, ym, yt = ys
    f1, f2 = (yp-ym)/2,(yp+ym)/2-f0
    assert yt == f0+2*f1+4*f2
    # This is a polynomial identity necessary for any actual finite q.
    # Do not discard residues with L=0, D=0 or E=0.
    res = f0*L*L+f1*J*L+f2*J*J
    if L:
        q = J/L
        assert res == L*L*f_direct(q)
    if D == 0:
        assert L
        assert f_direct(J/L) == -z**3*(z-1)**3/(8*(z-K(1)/2))
    if E == 0:
        assert L
        assert f_direct(J/L) == -z**3*(z-2)**3/(8*(z-1))
    return D,E,L,J,res

def main():
    assert len(sys.argv) == 2
    root = Path(sys.argv[1])
    for dirname,expected in PINS.items():
        assert sha256((root/dirname/"SHA256SUMS").read_bytes()).hexdigest() == expected, dirname
    roots = roots_of_shifted_derivative()
    flags = {x:[] for x in ("D=0","E=0","L=0,J!=0","L=J=0","resultant=0")}
    roles = list(permutations(range(6),3))
    assert len(set(roles)) == len(roles) == 120
    for role in roles:
        a,b,c = (roots[i] for i in role)
        t,z = b/a,c/a
        assert t and z and t != 1 and z != 1 and t != z
        D,E,L,J,R = triple_polynomials(t,z)
        for flag,condition in (
            ("D=0",not D),("E=0",not E),
            ("L=0,J!=0",not L and bool(J)),("L=J=0",not L and not J),
            ("resultant=0",not R),
        ):
            if condition:
                flags[flag].append(role)
    print("p=107, quadratic generator squared=2, six reflected interior roots verified")
    print("120 ordered roles; closed and independent integrated/linear-system evaluations agree")
    for flag,values in flags.items():
        print(flag+" roles:",values)

if __name__ == "__main__":
    main()
