from itertools import permutations
import sys

p = 113
D = [-1, 20, -120, 300, -330, 132]
roots = [x for x in range(p) if sum(c * pow(x,i,p) for i,c in enumerate(D)) % p == 0]
assert roots == [7,21,57,93,107]
d = [c * pow(D[-1], -1, p) % p for c in D]

def divide(coeff, t):
    q = [0]*(len(coeff)-1)
    for i in reversed(range(len(q))):
        q[i]=(coeff[i+1] + (t*q[i+1] if i+1<len(q) else 0))%p
    assert (coeff[0]+t*q[0])%p==0
    return q


def fit(prior, endpoint=None):
    coeff=d[:]
    for t in prior:
        coeff=divide(coeff,t)
    if endpoint is not None:
        c=[0]*(len(coeff)+1)
        for i,v in enumerate(coeff):
            c[i]-=endpoint*v
            c[i+1]+=v
        coeff=c
    assert len(coeff)==4 and coeff[-1]==1
    return coeff


def JF(t):
    return sum(c*pow(t,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(D))%p


def value(prior, endpoint=None, *, mark=1, trace=JF):
    x,y=prior[:2]
    coeff=fit(prior,endpoint)
    def I(k,t):
        return sum(c*pow(t,k+i+1,p)*pow(k+i+1,-1,p)
                   for i,c in enumerate(coeff))%p
    def E(t):
        return I(mark+1,t)-x*I(mark,t)
    return (trace(x)*E(y)-trace(y)*E(x))%p

for n,e,expected in [(2,None,24),(3,0,49),(3,1,101)]:
    product=1
    for tup in permutations(roots,n): product=product*value(tup,e)%p
    assert product==expected
    print(n,e,product)

if "--barycentric" in sys.argv[1:]:
    W = {t: sum(c*(pow(i+3,-1,p)-pow(i+2,-1,p))
                for i,c in enumerate(divide(d,t)))%p for t in roots}
    assert list(W.values()) == [90,36,6,36,90]
    product=1
    for x,y,z in permutations(roots,3):
        coeff=fit((x,y,z),0)
        def E(t):
            return sum(c*(pow(t,i+2,p)*pow(i+2,-1,p)-x*pow(t,i+1,p)*pow(i+1,-1,p))
                       for i,c in enumerate(coeff))%p
        product=product*(W[y]*E(y)-W[x]*E(x))%p
    assert product==67
    print("barycentric",product)


def replay_cubic_fit_mod5():
    """Optional F25 residue and half-valuation tests; default output stays mod 113."""
    class K:
        """F_5[t]/(t^2-t+1), a pair of coefficients."""
        def __init__(self,a=0,b=0): self.a,self.b=a%5,b%5
        def __add__(self,o):
            if not isinstance(o,K): o=K(o)
            return K(self.a+o.a,self.b+o.b)
        __radd__=__add__
        def __neg__(self): return K(-self.a,-self.b)
        def __sub__(self,o): return self+-o
        def __rsub__(self,o): return -self+o
        def __mul__(self,o):
            if not isinstance(o,K): o=K(o)
            return K(self.a*o.a-self.b*o.b,self.a*o.b+self.b*o.a+self.b*o.b)
        __rmul__=__mul__
        def __pow__(self,n):
            if n<0: assert self; n%=24
            return _product(self,n)
        def __truediv__(self,o): return self*((o if isinstance(o,K) else K(o))**-1)
        def __rtruediv__(self,o): return self**-1*o
        def __bool__(self): return bool(self.a or self.b)
        def __eq__(self,o):
            if not isinstance(o,K): o=K(o)
            return (self.a,self.b)==(o.a,o.b)
        def __repr__(self): return f"({self.a},{self.b})"

    def _product(x,n):
        result=K(1)
        for _ in range(n): result=result*x
        return result

    class Dual:
        """First half-valuation coefficient, epsilon^2=0."""
        def __init__(self,a=0,b=0):
            self.a=a if isinstance(a,K) else K(a)
            self.b=b if isinstance(b,K) else K(b)
        def __add__(self,o):
            if not isinstance(o,Dual):o=Dual(o)
            return Dual(self.a+o.a,self.b+o.b)
        __radd__=__add__
        def __neg__(self): return Dual(-self.a,-self.b)
        def __sub__(self,o): return self+-o
        def __rsub__(self,o): return -self+o
        def __mul__(self,o):
            if not isinstance(o,Dual):o=Dual(o)
            return Dual(self.a*o.a,self.a*o.b+self.b*o.a)
        __rmul__=__mul__
        def __pow__(self,n):
            if n<0:return Dual(self.a**-1,-self.b/(self.a*self.a))**(-n)
            r=Dual(1)
            for _ in range(n):r=r*self
            return r
        def __truediv__(self,o):return self*((o if isinstance(o,Dual) else Dual(o))**-1)
        def __rtruediv__(self,o):return self**-1*o
        def __bool__(self):return bool(self.a or self.b)

    q=[K(0,3),K(1,2),K(3,2),K(3,3)]
    assert all(t**4+(t-1)**4==0 for t in q) and len(set(map(repr,q)))==4
    D5=lambda t:2*t**5-1
    F=lambda t:t*D5(t)
    D4prime=lambda t:4*t**3+4*(t-1)**3
    S=lambda t:2*t**6+t**5-2*t**4-t**2
    dd=lambda f,x,y:(f(y)-f(x))/(y-x)
    def d2(f,x,y,z):
        return f(x)/(x-y)/(x-z)+f(y)/(y-z)/(y-x)+f(z)/(z-x)/(z-y)

    # One divergent fit root: regularized slopes of E/F and K/F.
    tests=[K(1)]*4
    for i,j in permutations(range(4),2):
        x,y=q[i],q[j]
        a,b=[q[k] for k in range(4) if k not in (i,j)]
        A=-(a+b)
        B0=a*b
        primitive=x**4/4+A*x**3/3+B0*x**2/2
        assert primitive
        B=x**5/primitive
        u3,u2,u1=A-x,B0-x*A,-x*B0
        assert u3-y==-2
        def U(t):return u3/(4*t)+u2/(3*t**2)+u1/(2*t**3)
        def H(t):return t/6+(u2-u3**2)/(4*t)+(u1-u3*u2)/(3*t**2)-u3*u1/(2*t**3)
        h=dd(H,x,y)
        d=dd(lambda t:S(t)/F(t)+U(t),x,y)
        for n,v in enumerate((primitive,h,d,h/2-d+1/B)):tests[n]=tests[n]*v
    print("one fit divergence: four 12-pair products",tests)
    assert tests == [K(4),K(2),K(2),K(2)]

    # Two divergent fit roots: second divided difference at value zero, then value 1/2.
    eps=Dual(0,1)
    survivors=[]
    for i,j,k,l in permutations(range(4)):
        x0,y0,z0,a0=[q[n] for n in (i,j,k,l)]
        d30,d20,d10=-(x0+y0+a0),x0*y0+a0*(x0+y0),-x0*y0*a0
        A0=x0**3/3-a0*x0**2/2
        assert A0
        V0=-x0**5/A0
        def H0(t):return d30/(4*t)+d20/(3*t**2)+d10/(2*t**3)
        if 1+V0*d2(lambda t:S(t)/F(t)+H0(t),x0,y0,z0):continue
        H=lambda t:1/(4*t)-(a0+x0)/(3*t**2)+a0*x0/(2*t**3)
        assert dd(H,x0,y0)
        # All coefficients of epsilon are homogeneous linear in the unit Jbar;
        # specialize Jbar=1. The first primitive solves L's epsilon coefficient.
        L0=-V0
        x,y,z,a=[Dual(t,-D5(t)/L0/D4prime(t)) for t in (x0,y0,z0,a0)]
        A=x**3/3-a*x**2/2
        f=x**5+Dual(V0,-2)*A+eps*(-x**4/4+a*x**3/3)
        assert not f.a
        L=Dual(L0,f.b/A0)
        V=-L-2*eps
        assert not (x**5+V*A+eps*(-x**4/4+a*x**3/3))
        d3,d2p,d1=-(x+y+a),x*y+a*(x+y),-x*y*a
        D=lambda f:d2(f,x,y,z)
        def H1(t):
            return (-eps*t**6/6+(-eps*d2p+V*d3)*t**4/4
                    +(-eps*d1+V*d2p)*t**3/3+V*d1*t**2/2)/F(t)
        third=(V-eps*d3)*(-1/L+D(lambda t:S(t)/F(t)))+D(H1)
        assert not third.a and third.b
        survivors.append(((i,j,k,l),third.b))
    print("two fit divergences: half-step coefficients",survivors)
    assert survivors==[((1,0,2,3),K(3,2)),((1,3,2,0),K(0,3)),
                       ((3,1,0,2),K(3,2)),((3,2,0,1),K(0,3))]


if "--cubic-p5" in sys.argv[1:]:
    replay_cubic_fit_mod5()


if "--legendre" in sys.argv[1:]:
    L = [1,-42,420,-1680,3150,-2772,924]
    def legendre(t):
        return sum(c*pow(t,i,p) for i,c in enumerate(L))%p
    product=1
    for tup in permutations(roots,3):
        product=product*value(tup,0,mark=0,trace=legendre)%p
    assert product==42
    print("legendre",product)
