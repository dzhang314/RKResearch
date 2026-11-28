"""Exact small quotient norms and algebraic fiber arithmetic over Q(sqrt(15))."""
from sympy import QQ, sqrt
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import fmpq_poly

K=QQ.algebraic_field(sqrt(15))
c=K.convert(sqrt(15)/5)
UF,u=field("u",K)
UR=UF.ring
VR,v=ring("v",UF)
a=UF(c)
z,o=UF.zero,UF.one

def L4(t):
    return t**4-6*t*t/7+UF(3)/35

def D0(t):
    return -2+t+4*t*t-t**3

def kap(t):
    return 1+2*t-t*t

def C(t):
    return 4*t**3-12*t*t+3*t+2

# The exact third residual from the literal arithmetic tap.
assert not (D0(u)*(1+4*u-4*u*u)+4*u*u*(3*u-2)+kap(u)*C(u))

def interp(xs,ys):
    ans=[z]*len(xs)
    for i,(x,y) in enumerate(zip(xs,ys)):
        p=[y]
        for j,w in enumerate(xs):
            if j==i:
                continue
            q=[z]*(len(p)+1)
            iv=o/(x-w)
            for k,h in enumerate(p):
                q[k]-=h*w*iv
                q[k+1]+=h*iv
            p=q
        ans=[p0+p1 for p0,p1 in zip(ans,p)]
    return ans

def at(p,t):
    y=0
    for h in reversed(p):
        y=y*t+h
    return y

def strip(p,guards):
    assert p
    for g in guards:
        while p.degree()>0:
            e=p.gcd(g.numer)
            if e.degree()==0:
                break
            p=p.exquo(e)
    return p.monic()

def safe(guards,*fs):
    for q in fs:
        assert strip(q.denom,guards).degree()==0

class KP:
    """Exact K[u] as P(u)+sqrt(15)*Q(u), with FLINT rational polynomials."""
    def __init__(self,p=0,q=0):
        self.p=fmpq_poly(p)
        self.q=fmpq_poly(q)
    @staticmethod
    def from_sym(p):
        t=[0]*(p.degree()+1) if p else []
        q=t.copy()
        for (k,),e in p.items():
            cs=e.to_list()
            t[k]=cs[-1]
            if len(cs)==2:
                q[k]=cs[0]
        return KP(t,q)
    def to_sym(self):
        out={}
        for k in range(max(len(self.p),len(self.q))):
            p,q=self.p[k],self.q[k]
            e=K.dom.convert(p)
            f=K.dom.convert(q)
            if f or e:
                out[(k,)]=K.new([f,e])
        return UR.from_dict(out)
    def __bool__(self):
        return bool(self.p or self.q)
    def __neg__(self):
        return KP(-self.p,-self.q)
    def __add__(self,b):
        return KP(self.p+b.p,self.q+b.q)
    def __sub__(self,b):
        return self+-b
    def __mul__(self,b):
        p,q,r,s=self.p,self.q,b.p,b.q
        return KP(p*r+15*q*s,p*s+q*r)

def lp(f,guards):
    """Clear only true guarded u denominators, retaining exact v degree."""
    q=UR.one
    for cf in f.values():
        assert strip(cf.denom,guards).degree()==0
        q=q.lcm(cf.denom)
    return [KP.from_sym((q.exquo(f[(i,)].denom)*f[(i,)].numer) if (i,) in f else UR.zero)
            for i in range(f.degree()+1)]

def prem(g,f):
    d=len(f)-1
    a=f[-1]
    g=g.copy()
    while len(g)>d:
        n=len(g)-len(f)
        b=g[-1]
        g=[a*c for c in g]
        for j,c in enumerate(f):
            g[n+j]=g[n+j]-b*c
        assert not g[-1]
        g.pop()
        while g and not g[-1]:
            g.pop()
    return g+[KP()]*(d-len(g))

def norm(g,f):
    """Exact quotient multiplication determinant with columns scaled by guarded units."""
    from itertools import permutations
    d=len(f)-1
    cols=[prem([KP()]*i+g,f) for i in range(d)]
    det=KP()
    for p in permutations(range(d)):
        q=KP(1)
        for i,j in enumerate(p):
            q=q*cols[i][j]
        parity=sum(p[i]>p[j] for i in range(d) for j in range(i+1,d))
        det=det-q if parity%2 else det+q
    return det.to_sym()

def fiber(polys,guard_polys,p):
    """Exact common v roots and saturation over K[u]/p for irreducible p."""
    U0,U1=UR.zero, UR.one
    def inv(a):
        s,t,g=a.gcdex(p)
        assert g.degree()==0
        return s.quo_ground(g.LC).rem(p)
    def cv(a):
        a=UF(a)
        return (a.numer*inv(a.denom)).rem(p)
    def trim(q):
        while q and not q[-1]:
            q.pop()
        return q
    def cp(f):
        f=VR(f)
        return trim([cv(f.get((i,),0)) for i in range(f.degree()+1)] if f else [])
    def div(a,b):
        if not b:
            raise ZeroDivisionError
        a=a.copy()
        q=[U0]*max(0,len(a)-len(b)+1)
        iv=inv(b[-1])
        while len(a)>=len(b):
            n=len(a)-len(b)
            h=(a[-1]*iv).rem(p)
            q[n]=h
            for j,y in enumerate(b):
                a[n+j]=(a[n+j]-h*y).rem(p)
            trim(a)
        return trim(q),a
    def gcd(a,b):
        while b:
            a,b=b,div(a,b)[1]
        if a:
            iv=inv(a[-1])
            a=[(y*iv).rem(p) for y in a]
        return a
    g=[]
    for f in polys:
        g=gcd(g,cp(f))
        if len(g)==1:
            break
    raw=len(g)-1
    assert raw>=0 # the graph polynomial keeps full degree
    filtered=[]
    for gi,h in enumerate(guard_polys):
        while len(g)>1:
            d=gcd(g,cp(h))
            if len(d)==1:
                break
            filtered.append((gi,len(d)-1))
            g,rem=div(g,d)
            assert not rem
    return raw,len(g)-1,filtered
