#!/usr/bin/env python3
"""Exact generic cubic pair, literal own-bank exclusions, and a new scalar seam."""
from math import comb, factorial, lcm
from pathlib import Path
from functools import cache
import resource
import sys
import time
import sympy as s
from sympy.polys.agca.extensions import FiniteExtension
from flint import fmpq, fmpq_mpoly_ctx, fmpz_mpoly_ctx

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-visible-ghost'))
from causal import profile, adv, cross, causal, z, u, v

ZK=fmpz_mpoly_ctx.get(('u','v','z'),ordering='lex')
QK=fmpq_mpoly_ctx.get(('u','v','z'),ordering='lex')
U,V,Z=ZK.gens(); Uq,Vq,Zq=QK.gens()


def content(P):
    return P/P.content()


def read(expr):
    PP=s.Poly(expr,u,v,z,domain=s.QQ).clear_denoms()[1].primitive()[1]
    return ZK.from_dict({e:int(c) for e,c in PP.terms()})


def write(A):
    return sum(int(c)*s.prod(t**i for t,i in zip((u,v,z),e)) for e,c in A.terms())


def makeZ(A):
    D=lcm(*(int(c.denominator) for c in A.to_dict().values()))
    return content(ZK.from_dict({e:int(c) for e,c in (D*A).to_dict().items()}))


def swapped(P):
    return P.context().from_dict({(j,i,k):c for (i,j,k),c in P.terms()})


def divides(A,B):
    Q,R=divmod(A,B); assert not R
    return Q


PTS=((0,3),(1,2),(2,1))
JETS=tuple((i,j) for i,m in PTS for j in range(m))
HERMITE=s.Matrix([[comb(k,j)*i**(k-j) if k>=j else 0 for k in range(6)] for i,j in JETS]).inv()


def jet(P,variable,i,j):
    m={}
    for e,c in P.terms():
        t=e[variable]
        if t<j:continue
        ee=list(e); ee[variable]=0; ee=tuple(ee)
        m[ee]=m.get(ee,0)+c*comb(t,j)*i**(t-j)
    return QK.from_dict(m)


def deflate(Q,P,variable):
    vals=[]
    for i,m in PTS:
        qj=[jet(Q,variable,i,j) for j in range(m)]; b=[]
        for j in range(m):
            R=jet(P,variable,i,j)-sum((b[h]*qj[j-h] for h in range(j)),QK.constant(0))
            b.append(divides(R,qj[0]))
        vals+=b
    X=QK.gens()[variable]
    def rat(a):return fmpq(int(a.p),int(a.q))
    H=sum((sum((rat(HERMITE[j,i])*g for i,g in enumerate(vals)),QK.constant(0))*X**j for j in range(6)),QK.constant(0))
    assert all(jet(H,variable,i,j)==g for (i,j),g in zip(JETS,vals))
    return divides(P-Q*H,X**3*(X-1)**2*(X-2))


@cache
def causal_core():
    Q,P=(read(e) for e in causal('A','A'))
    assert Q.degrees()==(3,3,6) and P.degrees()==(9,9,14)
    Qq,Pq=[QK.from_dict(A.to_dict()) for A in (Q,P)]
    Pv=deflate(Qq,Pq,1); assert Pv.degrees()==(9,3,14)
    Pu=deflate(Qq,Pv,0); assert Pu.degrees()==(3,3,14)
    assert Pu==swapped(Pu) and Q==swapped(Q)
    R=makeZ(Pu)
    J=Q.resultant(R,'v')
    assert J.degrees()==(18,0,46)
    K=content(divides(J,Z**16))
    assert K.degrees()==(18,0,30) and len(K.to_dict())==511
    assert len(K.factor()[1])==1 and K.factor()[1][0][1]==1
    return Q,R,K


def polynomial_gcd(P,Q,K):
    trim=lambda f: f[:next((i for i in range(len(f),0,-1) if f[i-1]),0)]
    a,b=trim(P),trim(Q)
    while b:
        inv=b[-1].inverse()
        while len(a)>=len(b):
            k=len(a)-len(b); t=a[-1]*inv
            for i,c in enumerate(b):a[k+i]-=t*c
            a=trim(a)
        a,b=b,a
    if not a:return []
    q=a[-1].inverse(); return [x*q for x in a]


def center_hits():
    Q,_,K=causal_core(); K=write(K)
    H,Lr=profile('A',u),profile('A',v); G=adv(Lr)
    T,L=cross(H,G),cross(H,G,1)
    fs=(4*u**2+u-2, u**5-9*u**4+14*u**3+16*u**2-6*u-4, 2*u**3-8*u**2+u+2)
    h3=4*u**3-12*u**2+3*u+2
    for j,(f,g,strip,deg) in enumerate(zip(fs,(u-2,u-1,h3),(Z**11*(U-2)**3,Z**8*(U-1)**3,Z**8),(18,21,21))):
        x=1+j*u
        assert s.expand(6*sum(c*x**i for i,c in enumerate(adv(H)))-f*g)==0
        if j==2:assert s.expand(2*sum(c*x**i for i,c in enumerate(H))+(1+2*u-u*u)*h3)==0
        ff=s.Poly(f,u,domain=s.QQ); assert ff.is_irreducible
        E=FiniteExtension(ff)
        C=read(z*L-(1+j*u)*T)
        P=Q.resultant(C,'v'); assert P.degrees()==(18 if j==0 else 21,0,29)
        D=divides(P,strip); assert D.degrees()[2]==deg
        def coefs(F):
            A=s.Poly(F,z); return [E.convert(A.nth(i)) for i in range(A.degree()+1)]
        assert polynomial_gcd(coefs(K),coefs(write(D)),E)==[E.one]
        print(f'own bank hit #{j+1}: degree {ff.degree()} spacing field, exact degree-{deg}/30 z gcd is 1')


def H2(t):
    return (2*t*t*(t-1),-2*t*(t-2)*(2*t-1),(t-2)*(t-1)**2)


def h(t):
    a,b,c=1,1+t,1+2*t
    return (-a*b*c,a*b+a*c+b*c,-(a+b+c),a)


def ell(t,x):
    k=1+2*t-t*t; d=-2+t+4*t*t-t**3; _,b,c=H2(t)
    return 3*k*b+c*(4*k+2*(x-1)*(k+1))-6*d*(x-1)


def pivot(t):
    return 4*t**3*(t-1)**2*(t-2)


def av(a):
    return tuple((a[i-1]/i if i else QK.constant(0))-(a[i] if i<len(a) else QK.constant(0)) for i in range(len(a)+1))


def cr(a,b,j=0):
    return sum(c*d*Zq**(i+k)*factorial(i+j)*factorial(k)/factorial(i+k+j+1) for i,c in enumerate(a) for k,d in enumerate(b))


@cache
def full_seam():
    Hu,Hv=H2(Uq),H2(Vq); fu,fv=av(Hu),av(Hv)
    T=cr(Hu,fv); A=Zq*cr(Hu,fv,1); B=Zq*cr(fu,Hv,1)
    hu,hv=h(Uq),h(Vq)
    c0,c1=cr(Hu,hv),Zq*cr(Hu,hv,1)
    d0,d1=cr(hu,Hv),Zq*cr(hu,Hv,1)
    Eh=ell(Uq,0)*T+(ell(Uq,1)-ell(Uq,0))*A
    Ek=ell(Vq,0)*T+(ell(Vq,1)-ell(Vq,0))*(Zq*T-B)
    R=-(A-B)*T*cr(hu,hv)*pivot(Uq)*pivot(Vq)-Eh*(c1*T-B*c0)*pivot(Vq)+Ek*(d1*T-A*d0)*pivot(Uq)
    S=makeZ(R); assert S.degrees()==(14,14,17) and S==swapped(S)
    assert min(k for _,_,k in S.to_dict())==2
    return divides(S,Z**2)


if __name__=='__main__':
    tic=time.monotonic()
    center_hits()
    print(f'doubly cubic causal pair and degree-(14,14,15) symmetric divided seam, {len(full_seam().to_dict())} terms')
    print(f'all passed in {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB max RSS')
