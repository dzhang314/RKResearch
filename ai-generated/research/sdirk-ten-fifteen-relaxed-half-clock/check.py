"""Rational interval certificate for the relaxed central data at epsilon=2^-30."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without Python optimization")


class Interval:
    def __init__(self, a, b=None):
        self.lo, self.hi = Q(a), Q(a if b is None else b)
        assert self.lo <= self.hi

    def __add__(self, y):
        y = y if isinstance(y, Interval) else Interval(y)
        return Interval(self.lo+y.lo,self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __sub__(self,y):
        return self+(-y)

    def __rsub__(self,y):
        return -self+y

    def __mul__(self,y):
        y = y if isinstance(y, Interval) else Interval(y)
        a=[x*z for x in (self.lo,self.hi) for z in (y.lo,y.hi)]
        return Interval(min(a),max(a))

    __rmul__ = __mul__

    def __truediv__(self,y):
        y = y if isinstance(y, Interval) else Interval(y)
        assert y.sign()
        return self*Interval(1/y.hi,1/y.lo)

    def __pow__(self,n):
        assert n >= 0
        y=Interval(1)
        for _ in range(n):
            y=y*self
        return y

    def sign(self):
        return 1 if self.lo>0 else -1 if self.hi<0 else 0


theta=Interval(Q(10163,10000),Q(2541,2500))
def quartic(t):
    return 11025*t**4+5100*t**3-4490*t**2-8628*t-3711
# Direct primitive check. Clearing (45*t+25)^2 leaves polynomials
# of degree at most four, so five rational evaluations certify both identities.
def mul(f,g):
    p=[Q(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            p[i+j]+=a*b
    return p


def J(f):
    p=[Q(0)]+[a/(i+1) for i,a in enumerate(f)]
    p[0]=-sum(a*(-1)**i for i,a in enumerate(p))
    return p


def integrate(f):
    return sum(J(f))


for t in range(5):
    d=45*t+25
    c=-Q(35*t*t+66*t+27,d)
    a=-Q(2*t,3)-c/2-Q(2,5)
    f=[Q(0),a,Q(t),c,Q(1)]
    g=[x*(-1)**i for i,x in enumerate(f)]
    assert integrate(mul(f,g))*d*d==Q(5,9450)*quartic(t)
    assert integrate(mul(f,J(g)))==0
    assert sum(x/(i+1) for i,x in enumerate(f))==0
print("PASS: the reflected profiles give the three primitive pairings.")


assert quartic(theta.lo)<0<quartic(theta.hi)
chi=-(35*theta**2+66*theta+27)/(45*theta+25)
alpha=-2*theta/3-chi/2-Q(2,5)
def f_right(y):
    return -alpha*y+theta*y**2-chi*y**3+y**4
eps=Q(1,2**30)
gamma=Q(32,225)
g1=gamma**2/2
gamma_clock=2*gamma-1
r0=Q(5,21)
m=Q(10,9)
def r(y):
    return y**4-m*y*y+r0
quad=r0/g1**2
k=gamma_clock*(gamma_clock**2-m)/g1
drift=-f_right(gamma_clock)/(gamma_clock*g1)
assert (theta-eps*drift**2/4).sign()==1

def norm(y):
    f=r(y)/quad+eps*f_right(y)
    d=-g1-k*y/quad+eps*drift*y
    return f*f-(k*y/quad)*f*d-(r(y)/quad)*d*d

# Irreducibility over R(Y): normalized discriminant is a monic even
# quartic. Its quadratic coefficient squared is not 4*r0.
assert (k*k/(4*quad)-m)**2 != 4*r0

windows=[(-91,-90),(-72,-71),(-54,-53),(-50,-49),(-1,1),
         (53,54),(90,91),(121,122)]
for l,h in windows:
    left,right=Q(l,100),Q(h,100)
    sign1,sign2=norm(left).sign(),norm(right).sign()
    assert sign1*sign2==-1
    if not left < gamma_clock < right and not left < 0 < right:
        Y=Interval(left,right)
        X=(Y-gamma_clock)/(2*gamma)
        z=g1*(1+2*X-X**2)
        ql=z*(z-g1)+eps*(f_right(Y)+drift*Y*z)
        assert ql.sign()
        print(l,h,sign1,sign2,"second-row residual sign",ql.sign())
    else:
        print(l,h,sign1,sign2,"first or virtual pair")
assert sum(Q(l,100) < gamma_clock < Q(h,100) for l,h in windows) == 1
assert all(not Q(-h,100) <= gamma_clock <= Q(-l,100) for l,h in windows)
for l,h in windows:
    if l < 0 < h:
        continue
    Y=Interval(Q(-h,100),Q(-l,100))
    X=(Y-gamma_clock)/(2*gamma)
    z=g1*(1+2*X-X**2)
    qr=z*(z+g1)+eps*(f_right(-Y)+drift*Y*z)
    assert qr.sign()
    print(-h,-l,"reflected second-row residual sign",qr.sign())
assert gamma-gamma**2-Q(1,8) == -Q(1217,405000)
print("PASS: eight simple real clock roots per half, with no eligible second pair in any ordering.")
