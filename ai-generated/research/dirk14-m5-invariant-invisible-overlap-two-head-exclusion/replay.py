#!/usr/bin/env python3
"""Independent fixed-prime multiplication determinants, plus field ingress."""
from math import isqrt, prod

D = [1, -27, 225, -825, 1485, -1287, 429]
ROOTS = {202751: [8122,39185,86172,116580,163567,194630],
         202987: [9318,19286,22445,180543,183702,193670]}


class Fp:
    def __init__(self, p):
        assert p > 1 and all(p%i for i in range(2,isqrt(p)+1))
        self.p = p

    def trim(self, f):
        f = [x%self.p for x in f]
        while f and f[-1] == 0: f.pop()
        return f

    def inv(self, x): return pow(x,-1,self.p)
    def at(self, f, i): return f[i] if i<len(f) else 0
    def sc(self, f, a): return self.trim([a*x for x in f])
    def add(self, f, g):
        return self.trim(self.at(f,i)+self.at(g,i) for i in range(max(len(f),len(g))))
    def sub(self, f, g): return self.add(f,self.sc(g,-1))
    def mul(self, f, g):
        h = [0]*max(0,len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                h[i+j] += x*y
        return self.trim(h)
    def ev(self, f, x):
        ans = 0
        for a in reversed(f): ans = (ans*x+a)%self.p
        return ans
    def div(self, f, g):
        f,g = self.trim(f),self.trim(g)
        inv = self.inv(g[-1])
        q = [0]*max(0,len(f)-len(g)+1)
        while len(f)>=len(g):
            i = len(f)-len(g)
            q[i] = inv*f[-1]%self.p
            f = self.sub(f,[0]*i+self.sc(g,q[i]))
        return self.trim(q),f
    def rem(self, f, g): return self.div(f,g)[1]
    def gcd(self, f, g):
        while g: f,g = g,self.rem(f,g)
        return self.sc(f,self.inv(f[-1])) if f else []
    def powmod(self, f, n, m):
        ans = [1]
        while n:
            if n&1: ans = self.rem(self.mul(ans,f),m)
            f = self.rem(self.mul(f,f),m)
            n //= 2
        return ans
    def interpolation(self, ts, ys):
        # Newton form, in ascending ordinary coefficients.
        ans,basis = [],[1]
        for t,y in zip(ts,ys):
            ans = self.add(ans,self.sc(basis,(y-self.ev(ans,t))*self.inv(self.ev(basis,t))))
            basis = self.mul(basis,[-t,1])
        return ans
    def norm(self, f, c):  # det of multiplication in F_p[V]/(c), cubic c
        a,b,d = ([self.at(col,i) for i in range(3)]
                 for col in (self.rem([0]*j+f,c) for j in range(3)))
        return (a[0]*(b[1]*d[2]-d[1]*b[2]) -
                b[0]*(a[1]*d[2]-d[1]*a[2]) +
                d[0]*(a[1]*b[2]-b[1]*a[2])) % self.p


def ingress():
    # Rabin criterion for degree 6, with 6's prime divisors 2 and 3.
    # D is primitive, and its leading term is a unit at 31.
    b = Fp(31)
    d = b.trim(D)
    assert len(d)==7
    x = [0,1]
    assert b.powmod(x,31**6,d)==x
    assert [b.gcd(d,b.sub(b.powmod(x,31**i,d),x)) for i in (2,3)]==[[1],[1]]
    print("degree-six field ingress: D irreducible modulo 31 (Rabin)")


def factors(l):
    return (l**3*(l+1)*(3*l+5)**5*(4*l+5)**3*(l-5)*(3*l-5),
            (l+1)**8*(3*l+5)**3*(4*l+5)**6)


def specialized(b, pcoef, r, l):
    p = b.p
    a = 5*(l+1)*(3*l+5)*(4*l+5)
    b2,c,d = -12*(3*l+5)*(4*l+5),36*(3*l+5),-24
    cubic = b.trim([d,c,b2,a])
    mul = lambda f,g: b.rem(b.mul(f,g),cubic)
    # The r-scaled ordinary polynomial P(Y) has algebra coefficients;
    # the separate exceptional V is handled only in the cubic algebra.
    P = [b.rem([0]*(5-i)+[pcoef[i]*r**i],cubic) for i in range(6)]
    Q = [0,d*b.inv(2),c*b.inv(3),b2*b.inv(4),a*b.inv(5),0]
    k0,a1 = -l*b.inv(30), (5-3*l)*b.inv(30)
    Qs = b.add(b.sc(Q,a1),b.sc(b.mul(cubic,[0,-1,l]),k0))
    n,w = 35-l,5*l*(l+5)
    A0,A1 = factors(l)
    s = n*l-w

    def evh(f,x,y,m):
        return sum(z*x**i*y**(m-i) for i,z in enumerate(f) if z)%p

    def pev(x,y):
        ans = []
        for i,z in enumerate(P):
            ans=b.add(ans,b.sc(z,x**i*y**(5-i)))
        return ans

    qf,qs = evh(Q,1,l,4),evh(Qs,n,w,5)
    pf,ps = pev(1,l),b.sc(pev(n,w),a1)
    h = l*qf*qs*s
    e = b.sc(b.sub(b.sc(ps,l*qf),b.sc(pf,qs)),l*w)
    f = b.sub(b.sc(pf,qs*n*l),b.sc(ps,l*qf*w))
    yq = [0]+Q
    # Horner reduction modulo the *monic* synthetic quadratic:
    # do not use the division-free power recurrence of replay.sing.
    j0 = b.sc([c,b2,a],b.inv(a))
    j1 = b.sc([b2,a],b.inv(a))
    z0,z1 = [],[]
    for i in reversed(range(6)):
        coef = b.sub(b.sub(b.sc(P[i],h),b.sc(f,Q[i])),b.sc(e,yq[i]))
        z0,z1 = b.sub(coef,mul(j0,z1)),b.sub(z0,mul(j1,z1))
    f0,f1 = [b.sc(t,a**5*b.inv(A0)) for t in (z0,z1)]
    return (a**10*b.norm(f0,cubic)*b.inv(A1)%p,
            a**9*b.norm(f1,cubic)*b.inv(A1)%p)


def split_replay(p):
    b = Fp(p)
    rts = ROOTS[p]
    assert len(set(rts))==6 and all(b.ev(D,r)==0 for r in rts)
    # Exact characteristic-zero degrees of the stripped resultants
    # are 45. This verifies their F_p images by 46 distinct samples.
    ts = [t for t in range(60) if all(f%p for f in factors(t))]
    lead = [1,1]
    for r in rts:
        pc,m = b.div(D,[-r,1])
        assert not m
        zz = [specialized(b,pc,r,t) for t in ts]
        h = [b.interpolation(ts[:46],[z[j] for z in zz[:46]]) for j in range(2)]
        assert all(len(f)==46 for f in h)
        assert [[b.ev(f,t) for f in h] for t in ts[46:]] == [list(z) for z in zz[46:]]
        assert b.gcd(*h)==[1]
        lead = [a*f[-1]%p for a,f in zip(lead,h)]
    assert lead==EXPECTED[p]
    print(f"{p}: six fixed proper places, degree 45/45 and coprime; leading products {lead}")


EXPECTED = {202751: [93732,66038], 202987: [51822,74359]}
if __name__=="__main__":
    ingress()
    for p in ROOTS: split_replay(p)
