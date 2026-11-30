#!/usr/bin/env python3
"""Exact visible-ghost branch gates; fractions plus finite extension arithmetic."""
from functools import lru_cache
from math import factorial
from itertools import product
import sympy as s

z,u,v=s.symbols('z u v')
kap=lambda t:1+2*t-t*t
d=lambda t:-2+t+4*t*t-t*t*t
cl=lambda t:4*t**3-12*t**2+3*t+2
def profile(phase,t):
    if phase=='Z': return (1,-2,s.Rational(1,2))
    return (t*t*(t-1),-t*(t-2)*(2*t-1),(t-2)*(t-1)**2/2)
def adv(a):
    return tuple((a[i-1]/s.Integer(i) if i else 0)-(a[i] if i<len(a) else 0)
                 for i in range(len(a)+1))
def cross(a,b,k=0):
    # Integrate (X/z)^k a(X) b(z-X). Scaled reads use no z division in this routine.
    return s.expand(sum(ai*bj*z**(i+j)*s.Rational(factorial(i+k)*factorial(j),factorial(i+j+k+1))
               for i,ai in enumerate(a) for j,bj in enumerate(b)))
@lru_cache(None)
def causal(h,k):
    H,K=profile(h,u),profile(k,v)
    HN,KN=adv(H),adv(K)
    T=cross(H,KN)
    assert s.expand(T-cross(HN,K))==0
    X,Y=cross(H,KN,1),cross(HN,K,1)
    S0,S1,S2=(cross(H,K,j) for j in range(3))
    return cross(HN,KN),s.expand(S2*T**2-(X+Y)*S1*T+X*Y*S0)

class Field:
    def __init__(self,p,dim):
        self.p=p
        self.dim=dim
        self.zero=(0,)*dim
        self.one=self.base(1)
        self._pm=p**dim
        assert all((x*x-2*x-1)%p for x in range(p))
        if dim==6:
            assert all((4*x**3-12*x*x+3*x+2)%p for x in range(p))
        self.iv2=pow(2,-1,p); self.iv4=pow(4,-1,p)
    def base(self,x):
        return (x%self.p,)+(0,)*(self.dim-1)
    def add(self,a,b): return tuple((x+y)%self.p for x,y in zip(a,b))
    def sub(self,a,b): return tuple((x-y)%self.p for x,y in zip(a,b))
    def mul(self,a,b):
        n=self.dim//2
        g=[[0]*3 for _ in range(2*n-1)]
        for i,j in product(range(self.dim),repeat=2):
            g[(i//2)+(j//2)][i%2+j%2]+=a[i]*b[j]
        for row in g:
            row[0]+=row[2]
            row[1]+=2*row[2]
        if n==3:
            for i in range(4,2,-1):
                for r in range(2):
                    g[i-1][r]+=3*g[i][r]
                    g[i-2][r]-=3*self.iv4*g[i][r]
                    g[i-3][r]-=self.iv2*g[i][r]
        return tuple(g[i][j]%self.p for i in range(n) for j in range(2))
    @lru_cache(None)
    def inv(self,a):
        assert a!=self.zero
        k=self._pm-2
        r=self.one
        while k:
            if k&1:r=self.mul(r,a)
            a=self.mul(a,a)
            k>>=1
        return r
    def norm(self,pol):
        p=list(pol)
        while p and p[-1]==self.zero:p.pop()
        return p
    def rem(self,p,q):
        r=self.norm(p)
        inv=self.inv(q[-1])
        while r and len(r)>=len(q):
            scale=self.mul(r[-1],inv)
            k=len(r)-len(q)
            for j,a in enumerate(q):r[k+j]=self.sub(r[k+j],self.mul(a,scale))
            r=self.norm(r)
        return r
    def gcd(self,p,q):
        while q:
            p,q=q,self.rem(p,q)
        if not p:return []
        inv=self.inv(p[-1])
        return [self.mul(c,inv) for c in p]
    def root_columns(self,pol,var):
        a=[]
        for cs in exact_coeffs(pol,var,self.dim):
            rr=[]
            for q in cs:
                rr.append(int(q.p)%self.p*pow(int(q.q),-1,self.p)%self.p)
            a.append(tuple(rr))
        return self.norm(a)

@lru_cache(None)
def exact_coeffs(P,var,dim):
    # Compact exact basis [1,v,u,uv,u²,u²v] in the clean-third computation.
    if dim==2:
        p=s.Poly(P,var,v,domain=s.QQ).as_expr()
        p=s.rem(p,v*v-2*v-1,v)
        p=s.Poly(p,var,v,domain=s.QQ)
    else:
        p=s.rem(s.rem(P,v*v-2*v-1,v),cl(u),u)
        p=s.Poly(p,var,u,v,domain=s.QQ)
    if p.is_zero:return ()
    out=[[s.Integer(0)]*dim for _ in range(p.degree(var)+1)]
    for ix,q in p.terms():
        if dim==2:out[ix[0]][ix[1]]=q
        else:out[ix[0]][2*ix[1]+ix[2]]=q
    return tuple(tuple(c) for c in out)

def leading_exact(P,var,kind):
    return len(exact_coeffs(P,var,kind))-1

def selected_cases():
    # Strip common guarded z factors in each exact polynomial even before specialization.
    for h,k in product('ZA',repeat=2):
        Q,P=causal(h,k)
        q=[Q,P]
        for j,e in enumerate(q):
            val=min(zj[0] for zj,c in s.Poly(e,z).terms() if c!=0)
            q[j]=s.expand(e/z**val)
        for i,x in [(1,1),(2,1+u),(3,3-u if h=='Z' else 1+2*u)]:
            a,b=(s.expand(E.subs(z,1+x)) for E in q)
            yield (f'live-{i}-{h}{k}',u,2,a,b)
        if h=='A':yield (f'clean-three-{h}{k}',z,6,*q)

