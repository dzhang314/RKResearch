#!/usr/bin/env python3
"""Two prescribed quadratic factors of the already-observed (69,101) probe."""
from hashlib import sha256
import json
from pathlib import Path
import sys

P = 643
SHA = "aa3fe94fc4491b918bbcb20095331c18717eb6d1c131738eb6cce7356d044f6c"
DIR = ("ai-generated/research/dirk14-width-twenty-low-nineteen-fourth-double-"
       "rank-zero-hidden-fifth-three-regular-gauss-paired-resultant-p643-probe")
ROLE = (69, 101)
ROOTS = (69, 101, 265, 322, 379, 543, 575)
FACTORS = ((189, 232), (-191, 422))
COFACTOR = [168, 81, 563, 641, 1]
PROPER = [73,52,453,607,133,57,169,561,642,527,512,102,19,316,384,
          201,563,225,479,354,1]


def need(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def mul_polys(f, g):
    h = [0] * (len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] = (h[i+j]+a*b) % P
    return h


def read_factor_data(path):
    raw = path.read_bytes()
    need(sha256(raw).hexdigest() == SHA, "pinned observed fixed-role JSON")
    row = json.loads(raw)
    need(row["prime"] == P and tuple(row["role"]) == ROLE
         and row["roles_tested"] == 1 and tuple(row["roots"]) == ROOTS,
         "scope and fixed roots")
    s = row["support"]
    f,g = ([b, a % P, 1] for a,b in FACTORS)
    h = mul_polys(f,g)
    need(h == COFACTOR == s["retained_non_ground_w_cofactor"], "quartic product")
    norm = [a*pow(-245,-1,P)%P for a in (-8,88,-333,490,-245)]
    need(norm == h, "normalized T=0 polynomial")
    g = h
    for root,count in ((1,2),(460,9),(515,5)):
        for _ in range(count):
            g = mul_polys(g,[(-root)%P,1])
    need(g == PROPER == s["proper_gcd"], "stored proper gcd multiplication")
    need(mul_polys(g,s["quadratic_leader_mass"]) == s["raw_gcd"],
         "unsaturated gcd multiplication")
    need(s["linear_crop_gcd"] == [428,1], "one previously cut finite leader root")
    return g


def field(a,b):
    """F_643[w]/(w^2+a*w+b), then its dual numbers."""
    class K:
        def __init__(self, c=0, d=0):
            self.c,self.d = c%P,d%P

        @staticmethod
        def lift(x):
            return x if isinstance(x,K) else K(x)

        def pair(self):
            return self.c,self.d

        def __bool__(self):
            return bool(self.c or self.d)

        def __eq__(self,y):
            return self.pair() == K.lift(y).pair()

        def __add__(self,y):
            y = K.lift(y)
            return K(self.c+y.c,self.d+y.d)

        __radd__ = __add__

        def __neg__(self):
            return K(-self.c,-self.d)

        def __sub__(self,y):
            return self + (-K.lift(y))

        def __rsub__(self,y):
            return K.lift(y) + (-self)

        def __mul__(self,y):
            y = K.lift(y)
            return K(self.c*y.c-b*self.d*y.d,
                     self.c*y.d+self.d*y.c-a*self.d*y.d)

        __rmul__ = __mul__

        def inv(self):
            n = (self.c*self.c-a*self.c*self.d+b*self.d*self.d)%P
            need(n != 0, "quadratic inverse unit")
            return K(self.c-a*self.d,-self.d)*pow(n,-1,P)

        def __truediv__(self,y):
            return self*K.lift(y).inv()

        def __rtruediv__(self,y):
            return K.lift(y)*self.inv()

        def __pow__(self,n):
            out = K(1)
            for _ in range(n):
                out = out*self
            return out

    class D:
        def __init__(self, x=0, dx=0):
            self.x,self.dx = K.lift(x),K.lift(dx)

        @staticmethod
        def lift(x):
            return x if isinstance(x,D) else D(x)

        def __add__(self,y):
            y = D.lift(y)
            return D(self.x+y.x,self.dx+y.dx)

        __radd__ = __add__

        def __neg__(self):
            return D(-self.x,-self.dx)

        def __sub__(self,y):
            return self + (-D.lift(y))

        def __rsub__(self,y):
            return D.lift(y) + (-self)

        def __mul__(self,y):
            y = D.lift(y)
            return D(self.x*y.x,self.x*y.dx+self.dx*y.x)

        __rmul__ = __mul__

        def inv(self):
            z = self.x.inv()
            return D(z,-self.dx*z*z)

        def __truediv__(self,y):
            return self*D.lift(y).inv()

        def __rtruediv__(self,y):
            return D.lift(y)*self.inv()

        def __pow__(self,n):
            out = D(1)
            for _ in range(n):
                out = out*self
            return out

    return K,D


def case(a,b,index):
    disc = (a*a-4*b) % P
    need(disc == 71 and pow(disc,(P-1)//2,P)==P-1,"irreducible quadratic")
    K,D = field(a,b)
    w = K(0,1)
    g,h,k,j = 5-7*w,2-3*w,5*w-3,1-2*w
    need(all((w,1-w,1+w,g,h,k,j)),"base-variable denominator units")
    u,z = g*w/(4*j),3*w/(4*j)
    ell,mid,low = h*(21*k*g+28*j),-(42*k*h+6*j),9*k
    U2 = -105*w*w+130*w-41
    discQ36 = 105*w**3-234*w*w+171*w-41
    need((U2.c,discQ36.c) == ((528,395),(545,284))[index],
         "Q leader/discriminant remainder constants")
    need(ell and 2*ell*z+mid and not (ell*z*z+mid*z+low), "simple T root")
    D0 = 1-3*w+4*u
    R0 = (1-w)/D0
    P0 = 3*(1-w)-2*j*z
    K0 = 1-3*w-2*k*z
    need(P0 == 3*h/2 and K0 and 21*k, "T branch K,D units")
    need(D0 == (1-w)*(1+w)/j and R0 == j/(1+w),
         "earlier raw denominator")
    need(w/4+(w-u)*R0 == 0, "zero Fw at simultaneous pole")

    x = D(w)
    ud,pd = D(u,-g*h/(6*j)),D(K(3)/2,1)
    bd,yd = 9*ud*ud/(6-pd),3*ud/pd
    rd = (1-x)/(1-3*x+2*yd)
    Sd = x**4/4-ud*x**3+bd*x*x/2
    F = Sd+rd*x*(x*x-3*ud*x+bd)*(x-yd)
    C = g*w**3*(9*(1-w)*(3-4*w)-g*w)/(36*j*(1+w))
    need(F.x == 0 and F.dx == C,"independent exact first coefficient")
    rho = w+(K(9)/4)*C/((1-w)**2*w*(K(1)/4+R0))
    cubic = -1+28*w-67*w*w+42*w**3
    need(cubic.c == (175,92)[index] and rho-u == w*cubic/(4*j*(1-w)**2)
         and rho-u,"forced root difference")
    need((5+14*b)%P != (-7*a)%P and u.d != 0,
         "non-ground companion labels")

    def V(t):
        v = K(1)
        for r in ROOTS:
            if r not in ROLE:
                v = v*(t-K(r)/ROLE[0])
        return v

    def S(t):
        return t*t*(t-2*u)**2/4

    Vu,V2u = V(u),V(2*u)
    need(Vu and V2u and S(u) == u**4/4 and S(u) and not S(2*u),
         "actual profile unit contradiction")
    return dict(factor=(b,a%P,1), discr=disc, T_z=z.pair(),
                U=u.pair(), Fw_first=F.dx.pair(), rho_minus_U=(rho-u).pair(),
                V_U=Vu.pair(), V_2U=V2u.pair())


def main():
    need(len(sys.argv) <= 2,"one optional pinned receipt path")
    src = Path(sys.argv[1]) if len(sys.argv)==2 else Path(DIR)/"receipt.json"
    g = read_factor_data(src)
    rows = [case(a,b,i) for i,(a,b) in enumerate(FACTORS)]
    print(json.dumps(dict(prime=P,role=ROLE,proper_gcd=g,
                          checked_quadratics=rows,pinned_receipt_sha256=SHA),
                     sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
