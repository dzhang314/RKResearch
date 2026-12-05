#!/usr/bin/env python3
"""Exact audit of tail-clock induction and six-stage quadratic obstruction."""
from math import factorial as fact,prod,comb
from fractions import Fraction as F
from random import Random
import sympy as S

leaf=()
def ext(t,h=1):
    for _ in range(h):t=(t,)
    return t
def append_leaves(t,q):return t+(leaf,)*q
def order(t):return 1+sum(map(order,t))
def fac(t):return order(t)*prod(map(fac,t))

# Verify every moment in the tail-clock induction from the actual tree
# factorials, before simplifying the coefficient of u.
u=S.symbols('u')
c=ext(leaf);c2=(leaf,leaf);d=ext(c)
count=0
for p in range(5,21):
    for j in range(4,p+1):
        h=j-4;dd=j-2;L=p-j+1
        for q in range(L+1):
            tt=[append_leaves(ext(t,h),q)for t in (c2,c,d)]
            assert all(order(t)<=p for t in tt)
            target=1/S.Integer(fac(tt[0]))-u/fac(tt[1])-(2-p*u)/fac(tt[2])
            formula=u*(S.Rational(p,dd+q+1)-S.Rational(dd,dd+q))/fact(dd)
            assert S.expand(target-formula)==0
            count+=1
        # Beta-integral identity, with exact polynomial integration.
        for m in (L-1,L):
            integral=sum(((-1)**q)*comb(m,q)*(F(p,dd+q+1)-F(dd,dd+q))for q in range(m+1))
            beta=F(fact(dd-1)*fact(m),fact(dd+m))
            expected=beta*dd*(F(p,dd+m+1)-1)
            assert integral==expected
            assert (integral>0 if m==L-1 else integral==0)
print(f'{count} exact tail-clock moment targets and all nonzero/zero induction integrals pass.')

# Root-leaf evaluation targets and alternative beta' row integral.
count=0
for p in range(5,21):
    r=p-5
    for n in range(1,6):
        # use chain and bush extremes; root-leaf ratio independent shape
        for t in set([ext(leaf,n-1),(leaf,)*(n-1)]):
            base=fac(t)
            total=F(0)
            for q in range(r+1):
                tq=append_leaves(t,q)
                assert order(tq)==n+q and F(fac(tq),base)==F(n+q,n)
                total+=F(((-1)**q)*comb(r,q),fac(tq))
            scaled=F(fact(p),fact(r))*total
            assert scaled==F(fact(p)*fact(n),fact(n+r)*base)
            count+=1
print(f'{count} exact alternative-row moment target checks pass.')

# Generic exact rational support in full p-component tableau, including
# repeated/negative clocks. We use chain nonzero to define P as in proof.
rng=Random(117007)
for p in range(5,21):
    c0=[0,1]+[rng.randint(-2,2)for _ in range(p-2)]
    A=[[F(0)]*p for _ in range(p)]
    for i in range(1,p):
        for j in range(1,i):
            A[i][j]=F(rng.choice([-3,-1,1,3]),rng.choice([1,2,3]))
        A[i][0]=F(c0[i])-sum(A[i][1:i])
    b=[F(rng.choice([-3,-1,1,3]),rng.choice([1,2,3]))for _ in range(p)]
    mv=lambda x:[sum(a*z for a,z in zip(row,x))for row in A]
    left=lambda x:[sum(x[i]*A[i][j]for i in range(p))for j in range(p)]
    weight=lambda x,y:sum(a*z for a,z in zip(x,y))
    beta=b[:]
    for _ in range(p-5):beta=left(beta)
    beta=[fact(p)*z for z in beta]
    assert beta[5:]==[0]*(p-5)
    cc=mv([1]*p);dd=mv(cc);c2=[z*z for z in cc]
    u0,v0,k0,w0=cc[1:5];D=dd[2]
    chi=weight(beta,mv(mv(dd)));mu=weight(beta,mv(dd))
    B=beta[4]*A[4][3];z=A[3][2]
    assert chi==B*z*D and chi!=0
    a=(weight(beta,mv(mv(c2)))-u0*mu)/chi
    P=[c*c-u0*c-a*d for c,d in zip(cc,dd)]
    assert P[:3]==[0,0,0]
    vec=P
    for j in range(4,p+1):
        assert vec[:j-1]==[0]*(j-1)
        f=[prod(cc[s]-x for s in range(j,p))for x in cc]
        killed=[x*y for x,y in zip(f,vec)]
        assert all(x==0 for i,x in enumerate(killed)if i!=j-1)
        vec=mv(vec)
    bp=[F(fact(p),fact(p-5))*bi*prod(cc[s]-ci for s in range(5,p))
        for bi,ci in zip(b,cc)]
    assert bp[5:]==[0]*(p-5)
    assert weight(bp,mv(mv(dd)))==bp[4]*A[4][3]*z*D
    # Exact two-stage support relation remains true for beta' even if
    # its chain happens to vanish in one of these non-target examples.
    assert weight(bp,[ci*x for ci,x in zip(cc,mv(dd))])==w0*weight(bp,mv(dd))+(k0-w0)*bp[3]*z*D
print('All full-vector support and alternative-row identities pass on p=5..20 rational tableaux.')

# Two-tail-node recurrence and limiting constants in the p6 obstruction.
b5,b6,w,x=S.symbols('b5 b6 w x')
m=lambda j:b5*w**j+b6*x**j
for j in (2,3):
    assert S.expand(m(j+2)-(w+x)*m(j+1)+w*x*m(j))==0
q={j:S.Rational(1,j+1)for j in range(2,6)}
K=S.Matrix([[q[3],-q[2]],[q[4],-q[3]]])
assert K.det()==S.Rational(1,240)
e1,e2=K.inv()*S.Matrix([q[4],q[5]])
assert (e1,e2)==(S.Rational(4,3),S.Rational(2,5))
assert e1**2-4*e2==S.Rational(8,45)
assert fac(ext(d,2))==120 and fac(append_leaves(ext(d,2),1))==144
last=S.Rational(120,144)
assert last==S.Rational(5,6)
assert last**2-e1*last+e2==-S.Rational(1,60)
assert F(2,6)==F(1,3)
print('Two-tail recurrence, limiting nodes, tall root-leaf factorials and final contradiction pass.')
