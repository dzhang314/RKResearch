#!/usr/bin/env python3
"""Exact four-clock projection and full finite-algebra obstruction certificates."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
import sympy as s
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-visible-ghost'))
from causal import profile,adv,cross,z,u,v
class Ext:
    def __init__(self,p,f,base=None):
        self.p=p;self.B=base;self.n=len(f)-1
        self.ZERO=base.zero if base else 0
        self.ONE=base.one if base else 1
        if not base:
            lead=pow(f[-1],-1,p)
            self.f=tuple((-x*lead)%p for x in f[:-1])
        else:
            lead=base.inv(f[-1])
            self.f=tuple(base.sub(self.ZERO,base.mul(x,lead)) for x in f[:-1])
        self.zero=(self.ZERO,)*self.n;self.one=(self.ONE,)+(self.ZERO,)*(self.n-1)
        self.size=(base.size if base else p)**self.n
    def coeff(self,x):return (x,)+(self.ZERO,)*(self.n-1)
    def const(self,x):return self.coeff(self.B.const(x) if self.B else x%self.p)
    def add(self,a,b):
        if self.B:return tuple(self.B.add(x,y) for x,y in zip(a,b))
        return tuple((x+y)%self.p for x,y in zip(a,b))
    def sub(self,a,b):
        if self.B:return tuple(self.B.sub(x,y) for x,y in zip(a,b))
        return tuple((x-y)%self.p for x,y in zip(a,b))
    def scale(self,a,x):
        if not self.B:return tuple((v*x)%self.p for v in a)
        return tuple(self.B.mul(v,x) for v in a)
    def mul(self,a,b):
        n=self.n
        out=[self.ZERO]*(2*n-1)
        if not self.B:
            for i,x in enumerate(a):
                if not x:continue
                for j,y in enumerate(b):
                    out[i+j]+=x*y
            for k in range(2*n-2,n-1,-1):
                x=out[k]%self.p
                if not x:continue
                for j,y in enumerate(self.f):
                    out[k-n+j]+=x*y
            return tuple(x%self.p for x in out[:n])
        E=self.B
        for i,x in enumerate(a):
            if x==E.zero:continue
            for j,y in enumerate(b):
                if y==E.zero:continue
                out[i+j]=E.add(out[i+j],E.mul(x,y))
        for k in range(2*n-2,n-1,-1):
            x=out[k]
            if x==E.zero:continue
            for j,y in enumerate(self.f):
                out[k-n+j]=E.add(out[k-n+j],E.mul(x,y))
        return tuple(out[:n])
    def power(self,a,k):
        f=self.one
        while k:
            if k&1:f=self.mul(a,f)
            a=self.mul(a,a);k>>=1
        return f
    @lru_cache(None)
    def inv(self,a):
        assert a!=self.zero
        ai=self.power(a,self.size-2)
        assert self.mul(a,ai)==self.one
        return ai
    def trim(self,p):
        p=list(p)
        while p and p[-1]==self.zero:p.pop()
        return p
    def gcd(self,p,q):
        p,q=self.trim(p),self.trim(q)
        while q:
            iq=self.inv(q[-1])
            while p and len(p)>=len(q):
                a=self.mul(p[-1],iq); i=len(p)-len(q)
                for j,b in enumerate(q):p[i+j]=self.sub(p[i+j],self.mul(a,b))
                p=self.trim(p)
            p,q=q,p
        if not p:return []
        a=self.inv(p[-1])
        return [self.mul(x,a) for x in p]
    def root(self):
        if self.n>=2:
            return (self.ZERO,self.ONE)+(self.ZERO,)*(self.n-2)
        return (self.f[0],)

l3=lambda x:20*x**3-30*z*x**2+12*z*z*x-z**3
l4=lambda x:70*x**4-140*z*x**3+90*z*z*x*x-20*z**3*x+z**4
x8=z-1
D=s.cancel((l4(x8-v)*l3(x8)-l3(x8-v)*l4(x8))/v).expand()
J=v**3-4*v*v-v+2
def d2(rear):
    if rear=='G': return D
    w=2-v if rear=='Z' else 2*v
    return s.cancel((D-D.subs(v,w))/(v-w)).expand()
def ff(P,x):
    return [f for f,k in s.factor_list(P,x)[1]]
@lru_cache(None)
def ca(front,rear):
    H=profile(front,u)
    K=(1+v,-2-v,s.Integer(1)) if rear=='G' else profile(rear,v)
    F,G=adv(H),adv(K)
    T,L,M=cross(H,G),cross(H,G,1),cross(F,K,1)
    S0,S1,S2=(cross(H,K,i) for i in range(3))
    Q=cross(F,G)
    P=s.expand(S2*T**2-(L+M)*S1*T+L*M*S0)
    def sat(f):
        fs=s.Poly(f,z,u,v,domain=s.QQ)
        nz=min(i[0] for i,c in fs.terms())
        return s.Poly(s.cancel(f/z**nz),z,u,v,domain=s.QQ).clear_denoms()[1].as_expr()
    return sat(Q),sat(P)
def coeffAt(P,ind,values,E):
    ids=list(values)
    PP=s.Poly(P,ind,*ids,domain=s.QQ)
    a=[E.zero]*(int(PP.degree(ind))+1)
    for ix,co in PP.terms():
        f=E.const(int(co.p)*pow(int(co.q),-1,E.p)%E.p)
        for j,t in zip(ix[1:],values.values()):
            if j:f=E.mul(f,E.power(t,j))
        a[ix[0]]=E.add(a[ix[0]],f)
    return a
def cases(rear):
    return ff(s.resultant(J if rear=='G' else D,d2(rear),v),z)
def verify_factor(rear,f,p):
    # All roots of the full reduced z polynomial are covered by the residue factors.
    fz=s.Poly(f,z,domain=s.QQ)
    fp=s.Poly(f,z,modulus=p)
    if fz.degree()!=fp.degree():return 'z shrink'
    try:
        F1=s.Poly(J if rear=='G' else D,v)
        F1=s.Poly(sum(s.rem(c,f,z)*v**m[0] for m,c in F1.terms()),v)
        F1=F1.as_expr()
        F2=d2(rear)
        cir=[]
        a_f, f_f = fp.factor_list()
        prod_f=s.Poly(a_f,z,modulus=p)
        for fac,exp in f_f:prod_f*=fac**exp
        assert prod_f==fp
        for fac,exp in f_f:
            E=Ext(p,[int(c) for c in fac.all_coeffs()[::-1]])
            assert E.power(E.root(),p**E.n)==E.root()
            for ell in s.factorint(E.n):
                # Separates exact irreducible degrees via Frobenius on the generator.
                x=E.sub(E.power(E.root(),p**(E.n//ell)),E.root())
                assert x!=E.zero and E.mul(x,E.inv(x))==E.one
            q=E.root()
            if q==E.zero:return 'z0'
            a,b=coeffAt(F1,v,{z:q},E),coeffAt(F2,v,{z:q},E)
            if a[-1]==E.zero:return 'v shrink'
            g=E.gcd(a,b)
            cir.append((fac.degree(),len(g)-1))
            if not g:return 'both zero'
            if len(g)==1:continue
            roots=[]
            if len(g)==2:roots=[(E,q,E.sub(E.zero,g[0]))]
            if len(g)==3:
                discr=E.sub(E.mul(g[1],g[1]),E.mul(E.const(4),g[0]))
                if discr==E.zero:
                    roots=[(E,q,E.mul(E.const(-pow(2,-1,p)),g[1]))]
                elif E.power(discr,(E.size-1)//2)==E.const(-1):
                    EE=Ext(p,g,E)
                    roots=[(EE,EE.coeff(q),EE.root())]
                else:return ('quadratic splits',cir)
            if not roots:return ('multiple v',cir)
            for EE,z0,t in roots:
              for front in 'ZA':
                Q,P=ca(front,rear)
                ap,bp=coeffAt(Q,u,{z:z0,v:t},EE),coeffAt(P,u,{z:z0,v:t},EE)
                # Full displayed u degrees, or a nonzero original constant.
                if front=='Z':
                    if ap[0]==EE.zero and bp[0]==EE.zero:return 'Z both zero'
                else:
                    if ap[-1]==EE.zero or bp[-1]==EE.zero:return 'u shrink'
                    h=EE.gcd(ap,bp)
                    if len(h)>1:return ('common u',cir,h)
        return ('OK',cir, s.degree(F1,v))
    except (AssertionError,ValueError) as e:return repr(e)

TESTS = {
    ('Z',1):(11,[(1,0)],2),
    ('Z',2):(13,[(2,0)],2),
    ('Z',9):(71,[(2,2),(7,2)],3),
    ('A',1):(11,[(1,0)],2),
    ('A',2):(13,[(2,1)],2),
    ('A',16):(11,[(4,1)]*4,3),
    ('G',18):(13,[(3,1),(6,1),(9,1)],3),
}

if __name__=='__main__':
    import warnings,resource,time
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    warnings.filterwarnings("ignore",category=SymPyDeprecationWarning)
    tic=time.monotonic()
    expect = {"Z": [(1,1),(2,1),(9,2)],
              "A": [(1,1),(2,2),(16,1)],
              "G": [(18,1)]}
    seen=set()
    for rear in 'ZAG':
        P=s.resultant(J if rear=='G' else D,d2(rear),v)
        fs=s.factor_list(P,z)[1]
        assert sorted((s.degree(f,z),k) for f,k in fs)==expect[rear]
        for f,mult in fs:
            deg=int(s.degree(f,z))
            p,components,dv=TESTS[(rear,deg)]
            assert s.isprime(p)
            tt=verify_factor(rear,f,p)
            assert tt==('OK',components,dv),(rear,deg,tt)
            seen.add((rear,deg))
            print(f'{rear} / z-degree {deg:2} multiplicity {mult}: p={p:2},'
                  f' literal v-polynomial degree={dv}, residue (z field, v gcd)={components}')
            print('  ',f)
    assert seen==set(TESTS)
    print(f'all checked; {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB peak')
