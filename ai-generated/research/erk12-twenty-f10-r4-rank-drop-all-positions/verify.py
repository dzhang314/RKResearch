"""Exact/finite-place contact replay for arbitrary last nonendpoint scalar site."""
from pathlib import Path
import sys
old=Path(__file__).resolve().parents[1]/'erk12-twenty-f10-r4-rank-drop-r-last'
sys.path.insert(0,str(old))
import audit as A
from flint import fmpq_poly as Q,nmod_poly
import sympy as S

def poly_last(r,p,q):
    g=lambda x:A.ev(A.GC,x)
    f=lambda x:A.ev(A.FC,x)
    e=2*r/3
    Ip=lambda x:x**4/4-(p+r)*x**3/3+p*r*x*x/2
    a,b=Ip(p)/g(p),Ip(q)/g(q)
    u=(q*b-p*a)/(b-a)
    zz=r*0
    oo=zz+1
    eps=(r-e)/(f(e)/g(e)-f(r)/g(r))
    c=e+eps*f(e)/g(e)
    N=[x*oo-c*y+eps*z for x,y,z in zip([0]+list(A.GC),list(A.GC)+[0],
                                       list(A.FC)+[0,0],strict=True)]
    rest=N[:]
    for w in (p,q):
        quot=[zz]*(len(rest)-1)
        quot[-1]=rest[-1]
        for j in range(len(quot)-2,-1,-1):quot[j]=rest[j+1]+w*quot[j+1]
        assert not (rest[0]+w*quot[0])
        rest=quot
    N0,Nu=N[0],A.ev(N,u)
    assert N0 and Nu and A.ev(N,oo) and u and u!=1 and 2*u!=1
    h=u*A.J(u)**2*N0
    t=6*(g(u)*N0-g(0)*Nu)
    L=[zz,zz,-A.J(u)/2,oo/3+A.J(u)/2,-2*oo/3,oo/3]
    return rest,[x*h+y*t for x,y in zip(A.GC,L,strict=True)],u

def exact_field_gcd(Aa,Bb):
    a=A.mon(A.trim(Aa));b=A.mon(A.trim(Bb))
    while b:a,b=b,A.mon(A.rem(a,b))
    return a

for name,pp in A.D['P']:
    P=Q(A.cv(pp));r=A.E(Q([0,1]),P)
    p,q=((2*r/3,9*r/8)if name=='p=e' else (7*r/5,2*r/3))
    N,L,u=poly_last(r,p,q)
    assert len(N)==5 and N[-1] and exact_field_gcd(N,L)==[A.E(1,P)]
    print(name,': exact short-field all-last-node gcd 1.')

POLY=[int(x)for f,n in A.D['R']if len(f)==73 for x in f]
for prime,r0,p0,q0,u0,gd in ((29,23,26,22,14,1),(37,4,5,28,33,0),(67,12,66,58,49,0)):
    P=nmod_poly(POLY,prime)
    assert P.degree()==72 and not P(r0) and P.derivative()(r0)
    x=nmod_poly([0,1],prime)
    def loc(P):
        v=0
        for z in reversed(P.coeffs()):
            v=(r0*v+int(z.numer())*pow(int(z.denom()),-1,prime))%prime
        return v
    s,t=[nmod_poly([loc(z)for z in f],prime)for f in (A.T1,A.T2)]
    assert (s.degree(),t.degree())==(4,4) and s.gcd(t)==x-p0
    r,p=x(r0),x(p0)
    q=r*(3*p-5*r)/(2*p-4*r)
    assert int(q)==q0 and len(set(map(int,(0,1,r,p,q,2*r/3))))==6
    N,L,u=poly_last(r,p,q)
    assert int(u)==u0
    c,d=[nmod_poly([int(z)for z in xs],prime)for xs in (N,L)]
    assert c.degree()==4
    g=c.gcd(d)
    assert g.degree()==gd
    if prime==29:assert g==x+4
    print('Degree-72 all-last-node place',prime,': gcd',g)

p,q,r=S.symbols('p q r')
d=2*p*q-3*p*r-4*q*r+5*r*r
assert S.expand(d.subs(p,r)-2*r*(r-q))==0
assert S.expand(d.subs(q,r)-r*(r-p))==0
print('First/second r excluded by distinctness; all later last-node choices covered.')
