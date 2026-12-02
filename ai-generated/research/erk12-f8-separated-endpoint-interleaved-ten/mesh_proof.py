"""Characteristic-zero scalar nodal attachment and rigorous split real roots."""
from fractions import Fraction
from itertools import combinations
from flint import arb,ctx,fmpq,fmpq_poly
from sympy import QQ
from sympy.polys.fields import field
from kernel import *
ctx.prec=740
z=arb(0);o=arb(1)

def Q(v=0,d=1):
    u=Fraction(v)/d
    return arb(fmpq(u.numerator,u.denominator))
def guard(v):assert 0 not in v,v
def eq(v):
    assert 0 in v and abs(v)<Q('1e-76'),v

def gate():
    K,x=field('x',QQ)
    q=lambda a=0,d=1:K(a)/d
    # Direct characteristic-zero solve, independent of the numerical pivot routine.
    a,u,S,T,H=q(1,3),q(1,2),q(13,20),q(43,100),q(21,25)
    X=[q(),q(1),a,a*u,S,T,H,x]
    V=nodal(X,q)
    m=[integ([q()]*j+V,q)for j in range(4)]
    D=m[0]*m[2]-m[1]*m[1]
    p=(-m[1]*m[2]+m[0]*m[3])/D
    c=(m[1]*m[3]-m[2]*m[2])/D
    W=[c,-p,q(1)]
    assert m[2]-p*m[1]+c*m[0]==m[3]-p*m[2]+c*m[1]==0
    g=lambda i:integ(mul(nodal(X[:i]+X[i+1:],q),W,q()),q)
    s,t=S/a,T/a
    rho=t*(4*s*t-6*s-3*t*t+4*t)/(s*s*(s-2))
    F=g(4)-rho*g(5)
    P=fmpq_poly([fmpq(str(F.numer.get((i,),0))) for i in range(F.numer.degree()+1)])
    D=fmpq_poly([fmpq(str(F.denom.get((i,),0))) for i in range(F.denom.degree()+1)])
    return P,D

def root(verbose=True):
    P,D=gate()
    assert P.degree()==3
    lo,hi=fmpq(41,1000),fmpq(42,1000)
    PL,PH=P(lo),P(hi);assert PL*PH<0
    hull=arb(arb((lo+hi)/2),arb((hi-lo)/2))
    guard(ev(list(map(arb,P.derivative().coeffs())),hull,z));guard(ev(list(map(arb,D.coeffs())),hull,z))
    for _ in range(385):
        mid=(lo+hi)/2; v=P(mid)
        assert v
        if v*PL>0:lo,PL=mid,v
        else:hi,PH=mid,v
    assert P(lo)*P(hi)<0 and hi-lo<fmpq(1,10**115)
    X=arb(arb((lo+hi)/2),arb((hi-lo)/2))
    residual,H=mesh(X,Q,guard);eq(residual)
    a,u,S,T,A,W=H;B=-W[1];disc=W[1]**2-4*W[0]
    assert disc>Q('.1')
    v=disc.sqrt()
    l,h=(B-v)/2,(B+v)/2
    for x in (l,h):eq(ev(W,x,z))
    Tnodes=[S,z,T,X,A,l,h,a*u,a,o]
    g=[integ(nodal(Tnodes[:i]+Tnodes[i+1:],Q),Q)for i in range(10)]
    for G in g:guard(G)
    mass=[G/ev(nodal(Tnodes[:i]+Tnodes[i+1:],Q),x,z)for i,(G,x)in enumerate(zip(g,Tnodes))]
    for k in range(12):eq(dot(mass,[x**k for x in Tnodes],z)-o/(k+1))
    assert min(abs(x-y)for x,y in combinations(Tnodes,2))>Q('.032')
    assert all(Q('.0008')<v<Q('.2')for v in mass),mass
    if verbose:
        print('Actual nodal ratio primitive cubic, unique simple real root in (0.041,0.042): exact sign, 385 bisections')
        print('Two exact split quadratic roots, 10 live scalar masses, all 12 ordinary bush moments, gaps >.032')
    return a,u,Tnodes,g,mass
if __name__=='__main__':root()
