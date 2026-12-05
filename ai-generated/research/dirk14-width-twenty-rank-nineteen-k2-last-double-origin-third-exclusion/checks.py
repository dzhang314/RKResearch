from itertools import permutations
from math import comb, isqrt, prod
import sys


class E:
    """The entire quadratic quotient F_p[t]/(t^2+B*t+C)."""
    p = 1
    B = C = 0

    def __init__(self, x=0, y=0):
        self.x, self.y = x % self.p, y % self.p

    def __add__(a, b):
        if isinstance(b, int):
            return E(a.x+b, a.y)
        return E(a.x+b.x, a.y+b.y)

    __radd__ = __add__

    def __neg__(a):
        return E(-a.x, -a.y)

    def __sub__(a, b):
        return a+(-b)

    def __rsub__(a, b):
        return -a+b

    def __mul__(a, b):
        if isinstance(b, int):
            return E(a.x*b, a.y*b)
        yy=a.y*b.y
        return E(a.x*b.x-a.C*yy,a.x*b.y+a.y*b.x-a.B*yy)

    __rmul__ = __mul__

    def norm(a):
        return (a.x*(a.x-a.B*a.y)+a.C*a.y*a.y)%a.p

    def unit(a, mode):
        if mode == "standard":
            return bool(a.norm())
        if a.y == 0:
            return bool(a.x)
        t = -a.x*pow(a.y,-1,a.p)%a.p
        return bool((t*t+a.B*t+a.C)%a.p)

    def inv(a):
        h = pow(a.norm(),-1,a.p)
        return E((a.x-a.B*a.y)*h,-a.y*h)


def red(x,p):
    return x%p if isinstance(x,int) else x


def solve(A, rhs, p):
    """Ordinary base-field elimination, with possibly quadratic-algebra RHS."""
    T = [[x%p for x in row] for row in A]
    v = list(rhs)
    n = len(T)
    for i in range(n):
        j = next(j for j in range(i,n) if T[j][i])
        T[i],T[j] = T[j],T[i]
        v[i],v[j] = v[j],v[i]
        h = pow(T[i][i],-1,p)
        T[i] = [x*h%p for x in T[i]]
        v[i] = red(v[i]*h,p)
        for j in range(n):
            if j == i:
                continue
            h = T[j][i]
            T[j] = [(w-h*x)%p for w,x in zip(T[j],T[i])]
            v[j] = red(v[j]-h*v[i],p)
    return v


def at(xs, ys, x, p, mode):
    if mode == "standard":
        ans = sum(y*(prod(x-z for z in xs if z!=w)*
                     pow(prod(w-z for z in xs if z!=w)%p,-1,p)%p)
                  for w,y in zip(xs,ys))
        return red(ans,p)
    cof = list(ys)
    for k in range(1,len(xs)):
        for j in range(len(xs)-1,k-1,-1):
            cof[j] = red((cof[j]-cof[j-1])*pow((xs[j]-xs[j-k])%p,-1,p),p)
    f = cof[-1]
    for j in range(len(xs)-2,-1,-1):
        f = red(cof[j]+(x-xs[j])*f,p)
    return f


def taps(xs, rhs, p, mode):
    if mode == "direct":
        return solve([[pow(x,j,p) for x in xs] for j in range(1,len(xs)+1)],rhs,p)
    entries = []
    for j,z in enumerate(xs):
        coef = [1]
        den = z
        for i,y in enumerate(xs):
            if i == j:
                continue
            new = [0]*(len(coef)+1)
            for k,u in enumerate(coef):
                new[k] -= y*u
                new[k+1] += u
            coef = [x%p for x in new]
            den = den*(z-y)%p
        entries.append(red(sum(u*v for u,v in zip(coef,rhs))*pow(den,-1,p),p))
    return entries


def check_order(p, xs, mode):
    a,b,c,d = xs
    q = lambda x,y: x*pow(y%p,-1,p)%p
    assert (a-3*b)%p and (3*a-b)%p
    g0 = q(a**3,6)
    l0 = q(a,2)
    if mode == "standard":
        t1 = q(-b*b*(a+b),2*a*(a-3*b))
        t2 = q(b*(a-b),a-3*b)
        g1 = q(-a*b*b*(3*a-b),6*(a-3*b))
    else:
        s = q(-3,a*a)
        t1,t2,g1 = solve([[a,b,0],[a*a,b*b,-1],[1,1,-s]],
                         [q(b*b,2),q(b**3,3),b],p)
    assert g0 and g1
    U = (q(3*a,2),q(t1*a**3+t2*b**3-q(b**4,4),g1))
    L = (l0,q(t1*g0+t2*g1,g1))
    V = (q(9*a*a,5),q(t1*a**4+t2*b**4-q(b**5,5),g1))
    W = (a*l0%p,q(t1*a*g0+t2*b*g1,g1))

    # At the third proper witness, the scalar laws express its taps
    # as r+s*y; the mark equation is quadratic in its own normalized head y.
    r = taps(xs[:3],[q(c*c,2),q(c**3,3),q(c**4,4)],p,mode)
    s = taps(xs[:3],[0,1,at(xs[:2],U,c,p,mode)],p,mode)
    A = (r[0]*g0+r[1]*g1)%p
    B = (s[0]*g0+s[1]*g1+r[2]-at(xs[:2],L,c,p,mode))%p
    C = s[2]%p
    assert A and C
    E.p, E.B, E.C = p,q(B,C),q(A,C)
    y = E(0,1)
    g = (E(g0),E(g1),y)
    row = [E(w,j) for w,j in zip(r,s)]
    assert y.unit(mode)
    V = (*V,(sum(t*pow(x,4,p) for t,x in zip(row,xs))-q(c**5,5))*y.inv())
    W = (*W,sum(t*x*h for t,x,h in zip(row,xs,g))*y.inv())

    # At the fourth proper witness, express all taps affinely in its
    # own head z using scalar probes. The two mark equations have the
    # same diagonal term up to the factor d, so their difference is affine.
    r = taps(xs,[q(d*d,2),q(d**3,3),q(d**4,4),q(d**5,5)],p,mode)
    s = taps(xs,[E(0),E(1),E(at(xs[:2],U,d,p,mode)),at(xs[:3],V,d,p,mode)],p,mode)
    Ld = at(xs[:2],L,d,p,mode)
    Wd = at(xs[:3],W,d,p,mode)
    e0 = sum(t*h for t,h in zip(r,g))
    e1 = sum(t*h for t,h in zip(s,g))+r[3]-Ld
    e2 = s[3]
    f0 = sum(t*(x-d)*h for t,x,h in zip(r,xs,g))
    f1 = sum(t*(x-d)*h for t,x,h in zip(s,xs,g))-(Wd-d*Ld)
    if mode == "standard":
        result = e0*f1*f1-e1*f0*f1+e2*f0*f0
    else:
        M = ((e2,e1,e0),(f1,f0,E()),(E(),f1,f0))
        result = sum((-1)**sum(j[k]>j[l] for k in range(3) for l in range(k+1,3))*
                     M[0][j[0]]*M[1][j[1]]*M[2][j[2]]
                     for j in permutations(range(3)))
    assert result.unit(mode)


def gaussian(mode):
    L = [(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    D = [j*L[j] for j in range(1,8)]
    dat = (
        (643,(69,101,265,322,379,543,575)),
        (1321,(86,267,486,661,836,1055,1236)),
        (2819,(492,824,1107,1410,1713,1996,2328)),
    )
    for p,want in dat:
        assert all(p%j for j in range(2,isqrt(p)+1)) and L[-1]%p
        assert all(p%j for j in (2,3,4,5,6))
        ev = lambda q,x: sum(a*pow(x,j,p) for j,a in enumerate(q))%p
        roots = tuple(x for x in range(p) if ev(L,x)==0)
        assert roots == want and len(roots) == 7 and 0 not in roots
        assert all(ev(D,x) for x in roots)
        n = 0
        for xs in permutations(roots,4):
            check_order(p,xs,mode)
            n += 1
        assert n == 840


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard","direct")
    gaussian(mode)
    print("four-row Gaussian obstruction: all 840 ordered roles pass at 643, 1321 and 2819")
    print("first two heads and third quadratic leading/constant terms are units")
    print("fourth homogeneous comparison is a unit on each entire third-head algebra")
