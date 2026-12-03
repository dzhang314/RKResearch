"""Standard-library controls for the two height cut, vertical laws, and twelve scalar reads."""
from fractions import Fraction as F
from itertools import product
from math import factorial


class Z:
    """Sparse commutative polynomial with integer coefficients in named variables."""
    def __init__(self, coeffs):
        if isinstance(coeffs, int):
            coeffs = {(): coeffs}
        self.d = {m: c for m, c in coeffs.items() if c}
    def __add__(self, o):
        o = obj(o)
        d = dict(self.d)
        for m, c in o.d.items():
            d[m] = d.get(m, 0) + c
        return Z(d)
    __radd__ = __add__
    def __neg__(self):
        return Z({m: -c for m, c in self.d.items()})
    def __sub__(self, o):
        return self + -obj(o)
    def __rsub__(self, o):
        return obj(o) + -self
    def __mul__(self, o):
        o = obj(o)
        d = {}
        for m, c in self.d.items():
            for n, e in o.d.items():
                key = tuple(sorted(m + n))
                d[key] = d.get(key, 0) + c*e
        return Z(d)
    __rmul__ = __mul__
    def __pow__(self, k):
        v = Z(1)
        for _ in range(k):
            v *= self
        return v
    def __eq__(self, o):
        return self.d == obj(o).d


def obj(o):
    return o if isinstance(o, Z) else Z(o)


def var(k):
    return Z({(k,): 1})


def two_site():
    r, e = [[[var(f'{n}{i}{j}') for j in range(2)] for i in range(2)] for n in 're']
    c0, c1, n = map(var, ['c0', 'c1', 'n'])
    def mat(f):
        return [[f(i, j) for j in range(2)] for i in range(2)]
    def det(a):
        return a[0][0]*a[1][1] - a[0][1]*a[1][0]
    s = var('s')
    t = mat(lambda i,j: r[i][1]*n*e[j][0])
    assert det(t) == 0
    for c in [(1,1), (c0,c1)]:
        b = mat(lambda i,j: sum(r[i][k]*c[k]*e[j][k] for k in range(2)))
        affine = mat(lambda i,j: b[i][j]+s*t[i][j])
        assert det(affine) == det(b)
    print('two central sites: det(strict) and both mixed determinants vanish as integer polynomial identities')


def vertical():
    g,h,z,m2,md = map(var, ['g','h','z','M2z','Md'])
    v = h*z
    d = g**2*z + 2*g*v + 2*m2 - h*v
    for x in (1,2):
        t = x*g
        beta = g**2 + 2*g*t - t**2
        sl = g**2*(3*t-2*g)
        f = 4*t*g**2 - beta*(2*g-t)
        H = sl*(h-t)*v - f*m2
        if x == 1:
            assert H == g**3*(g**2*z+g*v-d)
            MH = g**3*(g**2*v+g*m2-md)
            lhs = (h-g)*H-2*MH
            multiple = -g
        else:
            assert H == 4*g**3*(g**2*z-d)
            MH = 4*g**3*(g**2*v-md)
            lhs = h*H-MH
            multiple = -4*g
        assert lhs == multiple*(g**2*h*d-beta*md)
    c,w,u = map(var, ['c','b','u'])
    right = w*(c-(1-g))*(c-(1-g-u))*(c-(1-g-2*u))
    assert right == -w*((1-c)-g)*((1-c)-g-u)*((1-c)-g-2*u)
    print('both vertical differential laws and the reflected original nodal sign certified symbolically; no division')


def act(word, v):
    """Multiplication and integration in the x^j/j! basis."""
    for k, a in word:
        v = [(-a*(v[j] if j < len(v) else 0) +
              ((v[j-1] if k=='N' else j*v[j-1]) if j else 0))
             for j in range(len(v)+1)]
    return v


def read(word):
    return sum(a/F(factorial(j+1)) for j,a in enumerate(act(word,[1])))


def scalar_controls():
    def pair(v,o):
        return sum(a*b/F(factorial(i+j+1))
                   for i,a in enumerate(v) for j,b in enumerate(o))
    checks = 0
    for g,x,y,a,d in [(F(i,7),F(j,3),F(k,4),F(l,5),F(m,6)) for i,j,k,l,m in
            [(1,3,8,4,9),(3,6,4,-3,2),(0,3,8,5,-1),(-3,2,7,0,1),
             (1,0,0,0,0),(2,7,-9,4,1),(5,-3,12,5,6),(7,10,11,-4,5)]]:
        def mark(z): return ('C',z)
        n = ('N',g)
        def head(q):
            t=q*g
            beta=g*g+2*g*t-t*t
            return g*g*(3*t-2*g), 4*t*g*g-beta*(2*g-t)
        def phi(q):
            # Reflected local variable is 1-x. Retain both g^3/2 scales.
            return [g**3/2*z for z in
                    [2*g*g*q*q*(q-1),-2*g*q*(2*q-1)*(q-2),2*(q-1)**2*(q-2)]]
        sl,ff=head(x); sr,fr=head(y)
        early=[(sl,[n,mark(g+g*x)]),(-ff,[n,n])]
        late=[(-sr,[mark(1-g-g*y),n]),(-fr,[n,n])]
        for i,j,mid in product(range(2), range(2), ([],[mark(0)],[n])):
            left=n if j==0 else mark(a)
            right=n if i==0 else mark(d)
            literal=sum(v*w*read(p+[left]+mid+[right]+q) for v,p in early for w,q in late)
            direct=pair(act([left]+mid,phi(x)),act([n if i==0 else mark(1-d)],phi(y)))
            assert literal == (-direct if i else direct)
            checks += 1
    print(f'{checks} original entry controls via full words and reflected divided powers; signs and both unscaled heads agree')


if __name__=='__main__':
    two_site()
    vertical()
    scalar_controls()
