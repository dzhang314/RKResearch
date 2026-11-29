#!/usr/bin/env python3
"""Exact first-five eliminant and all exceptional fibres; requires python-flint 0.9.
Run this file directly. Only rational polynomial arithmetic is used."""
from flint import fmpq_mpoly_ctx
from math import factorial
from functools import reduce
from operator import mul

R=fmpq_mpoly_ctx.get(('t','s','z'),ordering='lex')
t,s,z=R.gens()
def prod(it):
    return reduce(mul,it,1)
L=lambda z:42*z**4-84*z**3+56*z**2-14*z+1
l=[1,-14,56,-84,42]
m=[factorial(j+1)*t**j*prod(h-s for h in range(j+2,6)) for j in range(5)]
phi=sum(a*b for a,b in zip(l,m))
def red(x):return divmod(x,phi)[1]
M=sum(l[k]*sum(m[j]*z**(k-1-j) for j in range(k)) for k in range(1,5))
N=-M
rows=[]
for j in range(4):
    N=red(m[j]*L(z)+z*N)
    rows.append([m[j],m[j+1],N/(j+2)])
def det(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return red(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))
f,g=det(rows[:3]),det(rows[1:])
print('f',f.degrees(),'g',g.degrees(),flush=True)
r=red(f.resultant(g,2))
assert f.degrees()[2]==g.degrees()[2]==2
S=phi.resultant(r,0)

from flint import fmpq_poly
ff=fmpq_poly([S.to_dict().get((0,j,0),0) for j in range(S.degrees()[1]+1)])
print('S deg', ff.degree(), 'term height',max(len(str(v))for v in ff.coeffs()),flush=True)
content,fac=ff.factor()
print('fac',[(a.degree(),b,str(a)if a.degree()<15 else None)for a,b in fac],flush=True)
import itertools
fs=[det([rows[i] for i in ids]) for ids in itertools.combinations(range(4),3)]
def univ(P,var):
    dd=P.to_dict(); a=[0]*3
    return fmpq_poly([dd.get(tuple(k if j==var else 0 for j in range(3)),0) for k in range(max(0,P.degrees()[var])+1)])
def rrpair(a,b):return red(a.resultant(b,2))
rs=[rrpair(a,b) for a,b in itertools.combinations(fs,2)]
print('joint gcd necessary on s incl singular',flush=True)
joint=ff
for rho in rs: joint=joint.gcd(univ(phi.resultant(rho,0),1))
print([(a.degree(),k,str(a)if a.degree()<3 else '') for a,k in joint.factor()[1]],flush=True)
for n in [2,3,4,-3,-4,-5]:
    tt=univ(phi.subs({'s':n}),0)
    for rho in rs:tt=tt.gcd(univ(rho.subs({'s':n}),0))
    expect={2:t,3:t**2,4:t**3*(5*t-2),-3:t-1,-4:(t-1)**2,-5:(t-1)**3}[n]
    assert tt/univ(expect,0)==tt.leading_coefficient()/univ(expect,0).leading_coefficient()
    print(n,tt.factor(),flush=True)
from flint import fmpq
for n,tt in [(4,fmpq(2,5)),(-3,fmpq(1)),(-4,fmpq(1)),(-5,fmpq(1))]:
    zzs=[univ(f_i.subs({'s':n,'t':tt}),2) for f_i in fs];zz=reduce(lambda a,b:a.gcd(b),zzs); assert zz==fmpq_poly([0,1] if n==4 else [-1,1]);print('fibre z (c8)',n,tt,zz.factor(),flush=True)
F=next(a for a,k in fac if a.degree()==12)
def Radd(a,b):return (a+b)%F
def Rmul(a,b):return (a*b)%F
def inv(a):
    g,sr,_=a.xgcd(F)
    assert g==1
    return sr%F
zero=fmpq_poly([]);one=fmpq_poly([1])
def trim(ps):
    while ps and not ps[-1]:ps.pop()
    return ps
def divrem(A,B):
    A=A[:];q=[zero]*max(0,len(A)-len(B)+1)
    while len(A)>=len(B):
        n=len(A)-len(B);c=Rmul(A[-1],inv(B[-1]))
        q[n]=c
        for j,b in enumerate(B):A[n+j]=Radd(A[n+j],-Rmul(c,b))
        trim(A)
    return q,A
def gcd(a,b):
    a,b=trim(a),trim(b)
    while b:a,b=b,divrem(a,b)[1]
    return [Rmul(v,inv(a[-1])) for v in a]
def eval_at(e,ti=None,zz=None):
    dg=e.degrees()
    v=0 if ti is None else 2
    coeff=[zero]*(dg[v]+1)
    for (i,j,k),n in e.to_dict().items():
        a=fmpq_poly([0]*j+[n])%F
        if ti is None:assert k==0
        else:a=Rmul(a,ti**i)
        if zz is None:coeff[i if ti is None else k]=Radd(coeff[i if ti is None else k],a)
        else:raise AssertionError()
    return trim(coeff)
TT=reduce(gcd,[eval_at(a) for a in [phi,*rs]]);assert len(TT)==2
t0=-TT[0]
ZZ=reduce(gcd,[eval_at(a,t0) for a in fs]);assert len(ZZ)==2
z0=-ZZ[0]

assert (42*z0**4-84*z0**3+56*z0**2-14*z0+1)%F == 0
assert F.degree()==12 and len(fac)==9
assert {tuple(a.coeffs()) for a,k in fac if a.degree()==1} == {
    (fmpq(n),fmpq(1)) for n in [0,3,4,5,-2,-3,-4,-5]
}
print("degree-12 fibre: unique t and z modulo F; L(z) remainder exactly zero")

# Separately handle t=0, where the scaled m_j used above may all vanish.
for k in range(1,5):
    mm=[fmpq(-l[k]),fmpq(0),fmpq(0),fmpq(0),fmpq(0)];mm[k]=fmpq(1)
    NN=-sum(l[j]*sum(mm[h]*z**(j-1-h) for h in range(j))for j in range(1,5))
    T=[]
    for j in range(4):
        NN=mm[j]*L(z)+z*NN
        T.append([mm[j],mm[j+1],NN/(j+2)])
    ds=[univ(det([T[i] for i in ids]),2) for ids in itertools.combinations(range(4),3)]
    common=reduce(lambda a,b:a.gcd(b),ds)
    assert common==fmpq_poly([0,1] if k in (1,4) else [1])
    print("t=0, s=",k+1,"fifth-row minors gcd:",common)

# t=2/5, s=4 has z=0. With m3 scaled to 1, the U5 moments
# are (-42,0,0,0,1,2); row j=1 of the next quadratic test suffices.
mm=[-42,0,0,0,1]
pp=sum(l[j]*sum(mm[h]*z**(j-1-h) for h in range(j))for j in range(1,5))
n1=mm[0]*L(z)-z*pp
n2=mm[1]*L(z)+z*n1
assert n2 == -42*z
print("exceptional (s,t,z)=(4,2/5,0): sixth row forces another zero clock")
