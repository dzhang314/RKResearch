"""Small deterministic, exact F_p[X] arithmetic used by the two cubic checks."""

from math import isqrt, prod


def split_roots(p):
    assert 132 % p and all(p % k for k in range(2, isqrt(p)+1))
    d = lambda x: (((((132*x-330)*x+300)*x-120)*x+20)*x-1) % p
    roots = [x for x in range(p) if d(x) == 0]
    assert len(roots) == 5 and all(x not in (0,1) for x in roots)
    assert all(d(1-x) == 0 for x in roots)
    return roots


def polynomials(p):
    def inv(x):
        assert x % p
        return pow(x % p, -1, p)

    class P:
        def __init__(self, values=0):
            if isinstance(values,int):
                values = [values]
            ans = [x % p for x in values]
            while ans and not ans[-1]:
                ans.pop()
            self.cv = tuple(ans)

        @property
        def deg(self):
            return len(self.cv)-1

        def __bool__(self):
            return bool(self.cv)

        def __getitem__(self,i):
            return self.cv[i] if 0 <= i < len(self.cv) else 0

        def __add__(self, other):
            other = other if isinstance(other,P) else P(other)
            return P(self[i]+other[i] for i in range(max(self.deg,other.deg)+1))

        __radd__ = __add__

        def __neg__(self):
            return P(-x for x in self.cv)

        def __sub__(self, other):
            return self + (-other)

        def __rsub__(self,other):
            return -self + other

        def __mul__(self, other):
            other = other if isinstance(other,P) else P(other)
            if not self or not other:
                return P()
            ans = [0]*(self.deg+other.deg+1)
            for i,x in enumerate(self.cv):
                for k,y in enumerate(other.cv):
                    ans[i+k] += x*y
            return P(ans)

        __rmul__ = __mul__

        def __pow__(self,e):
            assert isinstance(e,int) and e >= 0
            result = P(1)
            for _ in range(e):
                result = result*self
            return result

        def __divmod__(self,divisor):
            assert divisor
            q = [0]*max(0,self.deg-divisor.deg+1)
            r = self
            li = inv(divisor[divisor.deg])
            while r.deg >= divisor.deg:
                a = r.deg-divisor.deg
                f = r[r.deg]*li % p
                q[a] = f
                r = r-P([0]*a+[f])*divisor
            return P(q),r

        def __mod__(self,divisor):
            return divmod(self,divisor)[1]

    def inverse(f,chi):
        a,b = chi,f % chi
        u,v = P(0),P(1)
        while b:
            q,r = divmod(a,b)
            a,b,u,v = b,r,v,u-q*v
        assert a.deg == 0
        out = (u*inv(a[0])) % chi
        assert ((f*out) % chi).cv == (1,)
        return out

    def resultant(a,b):
        if not a or not b:
            return 0
        m,n = a.deg,b.deg
        if n == 0:
            return pow(b[0],m,p)
        r = a % b
        if not r:
            return 0
        sgn = -1 if m*n % 2 else 1
        return sgn*pow(b[n],m-r.deg,p)*resultant(b,r) % p

    return P,inv,inverse,resultant


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i,x in enumerate(rows[0]))


def cross(a,b):
    return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]


def quadratic(values,half):
    f0,f1,f2 = values
    lead = (f2-2*f1+f0)*half
    return f0,f1-f0-lead,lead


def quadratics_resultant(f,g):
    c,b,a = f
    h,e,d = g
    return (a*h-c*d)**2-(a*e-b*d)*(b*h-c*e)


def marks(w,z,p,inv):
    def polys(x):
        return [x % p, x*(x-1) % p, x*(x-1)*(x-w) % p, x*(x-1)*(x-w)*(x-z) % p]

    def integral(x):
        return [x*x*inv(2) % p, x*x*(2*x-3)*inv(6) % p,
                x*x*(3*x*x-4*(w+1)*x+6*w)*inv(12) % p,
                x*x*(12*x**3-15*(1+w+z)*x*x+20*(w*z+w+z)*x-30*w*z)*inv(60) % p]

    def card(x,y):
        others = [n for n in (1,w,z) if n != y]
        return prod(x-n for n in others)*inv(prod(y-n for n in others)) % p

    return polys,integral,card
