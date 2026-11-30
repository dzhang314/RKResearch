#!/usr/bin/env python3
"""Fixed-root exact Jacobi certificate for the dormant fifth."""
from itertools import permutations
from fractions import Fraction as F
from math import isqrt, prod
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly=None

D=[1,-27,225,-825,1485,-1287,429]
QC=[F(-4,35),F(6,7),F(-12,7),F(1)]
RP=[-3,12,-10]
PRIMES=(1237,1361,202751,202987)

def trim(f):
    i=len(f)
    while i and not f[i-1]:
        i-=1
    return tuple(f[:i])

def at(f,x):
    v=0
    for c in reversed(f):
        v=v*x+c
    return v

def div_q(f,g):
    assert g[-1]==1 and len(f)>=len(g)
    f=list(f)
    for j in range(len(f)-len(g),-1,-1):
        c=f[j+len(g)-1]
        for i,b in enumerate(g):
            f[j+i]-=c*b
    assert not any(f[len(g)-1:])
    return f[:len(g)-1]

assert all(sum(q/F(i+j+2) for i,q in enumerate(QC))==0 for j in range(3))
assert div_q([F(0)]+[q/F(i+2) for i,q in enumerate(QC)],QC)==[F(4)*x/1225 for x in RP]

class ZP:
    """Exact list polynomial operations in F_p[T], independent of FLINT."""
    def __init__(self,p):
        self.p=p
    def cn(self,x):
        x=F(x);return self.fix([x.numerator * pow(x.denominator,-1,self.p)])
    def fix(self,x):
        return trim([z%self.p for z in x])
    def add(self,f,g):
        out=list(f)+[0]*max(0,len(g)-len(f))
        for j,x in enumerate(g):
            out[j]+=x
        return self.fix(out)
    def scl(self,f,c):
        return self.fix([c*x for x in f])
    def sub(self,f,g):
        return self.add(f,self.scl(g,-1))
    def mul(self,f,g):
        if not f or not g:return ()
        out=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                out[i+j]+=x*y
        return self.fix(out)
    def lin(self,f,x):
        f=list(f)
        for j in range(len(f)-2,-1,-1):
            f[j]=(f[j]+x*f[j+1])%self.p
        assert not f[0]
        return tuple(f[1:])
    def rem(self,f,g):
        assert g
        f=list(f);inv=pow(g[-1],-1,self.p)
        for j in range(len(f)-len(g),-1,-1):
            c=f[j+len(g)-1]*inv%self.p
            for i,b in enumerate(g):
                f[j+i]=(f[j+i]-c*b)%self.p
        return trim(f[:len(g)-1])
    def gcd(self,f,g):
        while g:
            f,g=g,self.rem(f,g)
        assert f
        return self.scl(f,pow(f[-1],-1,self.p))
    def xrem(self,f,g):
        # Coefficient ring F_p[T], but monic in the distinct variable X.
        assert g[-1]==(1,)
        f=list(f)+[()] * max(0,len(g)-1-len(f))
        for j in range(len(f)-len(g),-1,-1):
            c=f[j+len(g)-1]
            for i,b in enumerate(g):
                f[j+i]=self.sub(f[j+i],self.mul(c,b))
        assert not any(f[len(g)-1:])
        return f[:len(g)-1]

def stdlib(p,a,b):
    R=ZP(p)
    P=[R.cn(c) for c in R.lin(R.lin(R.fix(D),a),b)]
    Q=[(0,)*(3-i)+R.cn(c) for i,c in enumerate(QC)]
    Ft=[(0,0,(-3)%p),(0,12),((-10)%p,)]
    q0,q1,q2,_=Q
    r0,r1,r2=R.xrem(P,Q)
    f01=R.sub(R.mul(r0,Ft[1]),R.mul(r1,Ft[0]))
    f02=R.sub(R.mul(r0,Ft[2]),R.mul(r2,Ft[0]))
    def exceptional(x):
        x2=x*x
        L=[R.add(q1,R.add(R.scl(q2,x),R.cn(x2))),R.add(q2,R.cn(x)),(1,)]
        qc=R.add(q0,R.add(R.scl(q1,x),R.add(R.scl(q2,x2),R.cn(x*x2))))
        p0,p1=R.xrem(P,L)
        u0,u1=R.xrem(Ft,L)
        return qc,R.sub(R.mul(p0,u1),R.mul(p1,u0))
    qa,ea=exceptional(a)
    qb,eb=exceptional(b)
    fs=(f01,f02,ea,eb,qa,qb)
    assert tuple(len(f)-1 for f in fs)==(5,4,5,5,3,3)
    assert all(f[-1] for f in fs)
    gs=tuple(R.gcd(f,g) for f,g in ((f01,f02),(qa,ea),(qb,eb),(qa,qb)))
    return fs,tuple(len(g)-1 for g in gs)

def fast(p,a,b):
    Fp=lambda L:nmod_poly(L,p)
    T=Fp([0,1]);unit=Fp([1])
    P,R=divmod(Fp(D),(T-a)*(T-b));assert R.is_zero()
    P=[Fp([int(c)]) for c in P.coeffs()]
    inv=lambda n:pow(n,-1,p)
    q0,q1,q2=-4*inv(35)*T**3,6*inv(7)*T**2,-12*inv(7)*T
    ft=[-3*T**2,12*T,Fp([-10])]
    def rem(f,g):
        f=f[:]
        for j in range(len(f)-len(g),-1,-1):
            s=f[j+len(g)-1]
            for i,c in enumerate(g):
                f[j+i]-=s*c
        assert all(v.is_zero() for v in f[len(g)-1:])
        return f[:len(g)-1]
    r0,r1,r2=rem(P,[q0,q1,q2,unit])
    d0=ft[1]*r0-ft[0]*r1
    d1=ft[2]*r0-ft[0]*r2
    def ex(x):
        L=[q1+q2*x+x*x,q2+x,unit]
        v0,v1=rem(P,L); w0,w1=rem(ft,L)
        return q0+q1*x+q2*x*x+x**3,v0*w1-v1*w0
    qa,ea=ex(a);qb,eb=ex(b)
    fs=(d0,d1,ea,eb,qa,qb)
    return tuple(tuple(int(c) for c in f.coeffs()) for f in fs),tuple(
        f.gcd(g).degree() for f,g in ((d0,d1),(qa,ea),(qb,eb),(qa,qb)))

if __name__=="__main__":
    for p in PRIMES:
        assert p>7 and 429%p and all(p%k for k in range(2,isqrt(p)+1))
        rs=[r for r in range(p) if at(D,r)%p==0]
        assert len(rs)==6 and 0 not in rs and 1 not in rs
        bad=[]
        leads=[]
        for a,b in permutations(rs,2):
            fs,gs=stdlib(p,a,b)
            if nmod_poly is not None:
                assert (fs,gs)==fast(p,a,b)
            leads.append(tuple(f[-1] for f in fs))
            if any(gs):bad.append((a,b,gs))
        if p==1361:
            assert bad==[(937,1134,(0,1,0,0)),(1134,937,(0,0,1,0))]
            print(f"{p}: false finite common roots {bad}; this residue characteristic is NOT used.")
        else:
            assert not bad
            print(f"{p}: 30 ordered pairs; all 120 gcd degrees zero; leading products "
                  f"{tuple(prod(row)%p for row in zip(*leads))}.")
    print("Exact rational Jacobi/remainder, modular polynomial arithmetic"+(" and FLINT." if nmod_poly is not None else "."))
