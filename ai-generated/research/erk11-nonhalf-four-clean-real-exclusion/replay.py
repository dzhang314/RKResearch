#!/usr/bin/env python3
"""Exact Q projection, then directed-ball real root and singular-fibre checks.
Requires python-flint==0.9.0; no floating-point approximations are trusted."""
from itertools import permutations, product
from math import prod
import flint
assert __debug__, "the replay requires active assertions"

F,U=flint.fmpq,flint.fmpq_poly
P=flint.fmpq_mpoly_ctx.get(('r','y','s','u','x'))
P2=flint.fmpq_mpoly_ctx.get(('r','y'))
r,y,s,u,x=P.gens()
rc,yc=P2.gens()
zero=P.from_dict({})

def coeff(f,j,k):
    return P.from_dict({v[:j]+(0,)+v[j+1:]:b
                       for v,b in f.to_dict().items() if v[j]==k})

def integral(f,k=0):
    out={}
    for (i,j,p,q,h),v in f.to_dict().items():
        key=(i,j,p,q,0)
        out[key]=out.get(key,0)+v/(h+1+k)
    return P.from_dict(out)

def det(M):
    return sum(((-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:]) *
                prod(row[i] for row,i in zip(M,p))
                for p in permutations(range(len(M)))),zero)

def planar(f):
    table=f.to_dict()
    assert all(k[2:]==(0,0,0) for k in table)
    return P2.from_dict({k[:2]:v for k,v in table.items()})

def univar(f,v):
    table=f.to_dict()
    assert all(k[1-v]==0 for k in table)
    return U([table.get((j,0) if v==0 else (0,j),0)
              for j in range(f.degrees()[v]+1)])

def monic(f):
    return f/f.leading_coefficient()

def compare_associates(f,g):
    return f*g.leading_coefficient()==g*f.leading_coefficient()

def project(f,g,v):
    return univar(f.resultant(g,1-v),v)

a=6*r**2-16*r+12
d=a-6*y*y
n=2*a+6*y*(2*r-3)
theta=1-y
# Qd/y with t=n/d; d,y are already known nonzero.
Q=12*(2*r+2*y-3)*(1-x)**2+3*d*(1-x)-n*y

def I(j,v):
    return sum((coeff(Q,4,k)*v**(j+k+1)/(j+k+1) for k in range(3)),zero)
def J(j,v):
    return I(j,F(1))-I(j,v)
assert I(1,r).is_zero()
assert (J(1,theta)-J(0,theta)).is_zero()

m=[integral((x-r)*x*(1-x)*(x-theta)*Q,j) for j in range(5)]
L=planar(det([m[j:j+3] for j in range(3)]))
D=m[0]*m[2]-m[1]**2; DD=planar(D)
S=m[0]*m[3]-m[1]*m[2]; SS=planar(S)
T=m[1]*m[3]-m[2]**2; TT=planar(T)
V=planar(m[0]*m[4]-m[2]**2)
assert L.degrees()==(9,9) and DD.degrees()==(6,6)
Dproj=[]
for v in (0,1):
    R=[project(DD,G,v) for G in (SS,TT,V)]
    assert [f.degree() for f in R]==[60,60,60]
    assert R[0].gcd(R[1]).gcd(R[2])==monic(U([-3,4])**4)
    Dproj.append(R[0])
print("Singular chart: three degree-60 projections in each coordinate; "
      "exact gcd (4z-3)^4 up to scale.")

A=(x-u)*(x-theta)*(x-1)
M1,M2=integral(Q*A,1),integral(Q*A,2)
Fwd=s*(s*M1-M2)*(-I(2,r))+r*(M2-r*M1)*(r*I(1,s)-I(2,s))
B=x*(x-r)*(x-s)
N1,N2=integral(Q*(1-x)*B),integral(Q*(1-x)**2*B)
v,w=1-u,1-theta
Bwd=w*(w*N1-N2)*((theta+1)*J(1,u)-theta*J(0,u)-J(2,u)) + \
    v*(N2-v*N1)*(J(0,theta)-J(2,theta))
H=D*s*s-S*s+T

def eliminant(f, expected_content, expected_d_powers):
    nu=f.degrees()[3]
    g=sum((coeff(f,3,k)*(S-D*s)**k*D**(nu-k)
           for k in range(nu+1)),zero)
    while g and (k:=g.degrees()[2])>=2:
        g=D*g-coeff(g,2,k)*s**(k-2)*H
    A0,A1=map(planar,(coeff(g,2,0),coeff(g,2,1)))
    content=A0.gcd(A1)
    assert compare_associates(content,expected_content)
    a,b=A0//content,A1//content
    E=DD*a*a+SS*a*b+TT*b*b
    for i in range(expected_d_powers):
        E,rem=divmod(E,DD)
        assert rem.is_zero()
    assert E.gcd(DD).degrees()==(0,0)
    return E

EF=eliminant(Fwd,rc*DD**4,1)
EB=eliminant(Bwd,yc*DD**7,3)
assert EF.degrees()==(36,34) and EB.degrees()==(34,36)

projs=[[project(L,E,v) for E in (EF,EB)] for v in (0,1)]
assert [[f.degree() for f in row] for row in projs]==[[522,522],[522,522]]
GG=[row[0].gcd(row[1]) for row in projs]
assert [f.degree() for f in GG]==[246,246]
G=[monic(f//f.gcd(f.derivative())) for f in GG]
assert G[0]==G[1] and G[0].degree()==43
facs=G[0].factor()[1]
assert sorted([f.degree() for f,mul in facs])==[1,1,3,38]
assert all(mul==1 for f,mul in facs)
small={monic(U([-1,1])).__str__(),monic(U([-3,4])).__str__(),
       monic(U([-1,9,-28,21])).__str__()}
assert small=={str(monic(f)) for f,mult in facs if f.degree()<38}
print("Guarded chart: two degree-522 projections per coordinate; gcd 246; "
      "same squarefree degree-43 support (degrees 1,1,3,38).")

# FLINT's complex_roots on exact fmpq_poly polynomials gives certified
# complex enclosures. Share the cache whenever the exact monic factor is
# the same, so each root token (factor, index) has exactly one meaning.
flint.ctx.prec=768
cache={}
def roots(f):
    result=[]
    count=0
    for fac,mult in f.factor()[1]:
        fac=monic(fac)
        key=str(fac)
        if key not in cache:
            rr=fac.complex_roots()
            assert len(rr)==fac.degree() and all(n==1 for box,n in rr)
            cache[key]=[(fac,j,box) for j,(box,n) in enumerate(rr)]
        result.extend(cache[key])
        count+=mult*len(cache[key])
    assert count==f.degree()
    assert all(not a[2].overlaps(b[2]) for i,a in enumerate(result)
               for b in result[i+1:])
    return result

gg=roots(G[0])
# For all non-real boxes the sign of imag is strict, not numerical.
assert all(box.imag.is_zero() or box.imag>0 or box.imag<0 for _,_,box in gg)
real=sorted([(fac,j,box) for fac,j,box in gg if box.imag.is_zero()],
            key=lambda item:item[2].real.mid())
assert len(real)==11
assert all(a[2].real<b[2].real for a,b in zip(real,real[1:]))
dy=roots(Dproj[1])
assert len(dy)==57
print("Root census: exactly 11 real roots, strictly sorted and disjoint; "
      "57 distinct certified complex roots for the singular-fibre match.")

# Evaluate as directed Arb or Acb balls, or as exact flint rationals.
def ev(f,a,b):
    dx,dy=f.degrees()
    xx=[1]+[a**i for i in range(1,dx+1)]
    yy=[1]+[b**j for j in range(1,dy+1)]
    return sum(c*xx[i]*yy[j] for (i,j),c in f.to_dict().items())

Dlead=P2.from_dict({(i,0):v for (i,j),v in DD.to_dict().items()
                    if j==DD.degrees()[1]})
rema=[]
rejected=0
for i,j in product(range(11),repeat=2):
    fr,ir,xr=real[i]
    fy,iy,yy=real[j]
    for label,E in [('L',L),('F',EF),('B',EB)]:
        value=ev(E,xr.real,yy.real)
        if value>0 or value<0:
            sign='+' if value>0 else '-'
            print(f"Reject ({i+1:2},{j+1:2}): {label}{sign}")
            rejected+=1
            break
    else:
        rema.append((i,j))
        if fr.degree()==fy.degree()==1:
            r0,y0=-fr[0]/fr[1],-fy[0]/fy[1]
            assert ev(DD,r0,y0)==0
            print(f"Exceptional ({i+1:2},{j+1:2}): exact rational D=0")
            continue
        # dr(r)=0 exactly and D retains its leading y coefficient.
        # Therefore D(r,Y) and S(r,Y) have a common finite complex root.
        assert (Dproj[0]%fr).is_zero()
        lead=ev(Dlead,xr.real,yy.real)
        assert lead>0 or lead<0
        # Its ordinate is a zero of dy. Interval exclusions on all 57
        # candidates isolate exactly one; assert the same exact factor
        # and the same root token as the candidate ordinate.
        feasible=[(fac,k) for fac,k,z in dy if ev(DD,xr.real,z).contains(0)
                  and ev(SS,xr.real,z).contains(0)]
        assert feasible==[(fy,iy)]
        print(f"Exceptional ({i+1:2},{j+1:2}): exact factor/root match, "
              f"degree {fy.degree()}, D-leading sign {'+' if lead>0 else '-'}")
assert rejected==110 and len(rema)==11
print("Complete real exclusion: 110 strict signs and 11 exact forbidden "
      "D=0 matches. No real guarded widths.")
